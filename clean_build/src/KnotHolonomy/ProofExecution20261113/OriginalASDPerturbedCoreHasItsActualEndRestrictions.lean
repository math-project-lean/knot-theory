import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

universe u

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private boundary_inclusion_derivative_is_invertible restriction_connection_unique
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private complementInclusionInvertible openEndImmersion
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private end_unitary_read model_action
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers
open private originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private chartComponent_smoothAt
  from KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

private abbrev Boundary (K : Representative) (side : Bool) :=
  Complement (ASDGeometry.endKnot (K := K) side)

private abbrev EndDomain := UnitS3 × Completion.PositiveTime

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private def sliceParameter (side : Bool) (r : Completion.PositiveTime)
    (x : Boundary K side) : EndDomain := (x.val, r)

private theorem slice_off_axis (G : Completion.Geometry d) (side : Bool)
    (r : Completion.PositiveTime) (x : Boundary K side) :
    ASDGeometry.openEndMap (d := d) side (sliceParameter side r x) ∉
      range (Completion.surfaceMap d) := by
  cases side
  · change sliceParameter false r x ∉ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
    rw [G.innerOpenEnd_surface_preimage]
    exact x.property
  · change sliceParameter true r x ∉ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
    rw [G.outerOpenEnd_surface_preimage]
    exact x.property

private def endSlice (G : Completion.Geometry d) (side : Bool)
    (r : Completion.PositiveTime) (x : Boundary K side) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side (sliceParameter side r x) (slice_off_axis G side r x)

private theorem slice_parameter_smooth (side : Bool) (r : Completion.PositiveTime) :
    ContMDiff (𝓡 3) Completion.ambientEndModel ∞ (sliceParameter (K := K) side r) :=
  (contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen (ASDGeometry.endKnot (K := K) side))).prodMk
    contMDiff_const

private theorem end_slice_smooth (G : Completion.Geometry d) (side : Bool)
    (r : Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 3) (𝓡 4) ∞ (endSlice G side r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen _).mp
  exact (openEndImmersion G side).contMDiff.comp (slice_parameter_smooth side r)

private theorem end_slice_derivative (G : Completion.Geometry d) (side : Bool)
    (r : Completion.PositiveTime) (x : Boundary K side) (w : TangentSpace (𝓡 3) x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let p := sliceParameter side r x
    mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) x w =
      ASDGeometry.endVector G side p (slice_off_axis G side r x)
        (mfderiv (𝓡 3) Completion.ambientEndModel (sliceParameter side r) x w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p
  let q := endSlice G side r x
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  let f := ASDGeometry.openEndMap (d := d) side
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) inc q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) q).mdifferentiableAt (by simp)
  have hs := (end_slice_smooth G side r x).mdifferentiableAt (by simp)
  have hf := ((openEndImmersion G side).contMDiff p).mdifferentiableAt (by simp)
  have hp := (slice_parameter_smooth side r x).mdifferentiableAt (by simp)
  have hI := mfderiv_comp x (f := endSlice G side r) (g := inc) hi hs
  have hF := mfderiv_comp x (f := sliceParameter side r) (g := f) hf hp
  change mfderiv (𝓡 3) (𝓡 4) (f ∘ sliceParameter side r) x = _ at hI
  have h := hI.symm.trans hF
  exact ((complementInclusionInvertible G q).inverse_apply_eq.mpr
    (DFunLike.congr_fun h w).symm).symm

private theorem slice_spatial_derivative (G : Completion.Geometry d) (side : Bool)
    (r : Completion.PositiveTime) (p : EndDomain) (hr : p.2 = r)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) (hv : v.2 = 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let x := ASDGeometry.endBoundaryPoint G side p hp
    mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) x (ASDGeometry.endSpatialVector G side p hp v) =
      ASDGeometry.endVector G side p hp v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨y,t⟩ := p
  change t = r at hr
  subst t
  intro x
  let inc := (Subtype.val : Boundary K side → UnitS3)
  have hi := (contMDiff_subtype_val (I := 𝓡 3)
    (U := complementOpen (ASDGeometry.endKnot (K := K) side)) (n := ∞) x).mdifferentiableAt (by simp)
  let w := ASDGeometry.endSpatialVector G side (y,r) hp v
  have hd : mfderiv (𝓡 3) Completion.ambientEndModel (sliceParameter side r) x w = v := by
    unfold sliceParameter
    rw [mfderiv_prodMk hi (mdifferentiableAt_const (c := r)), mfderiv_const]
    apply Prod.ext
    · exact ((boundary_inclusion_derivative_is_invertible x).inverse_apply_eq.mp rfl).symm
    · exact hv.symm
  change mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) x w = _
  rw [end_slice_derivative G side r x w, hd]
  rfl

variable {G : Completion.Geometry d}

private def oneFormMap (E : FramedSU2Bundle.{u} d G)
    (T : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q :=
  (ContinuousMultilinearMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (T q)

private theorem oneFormMap_apply (E : FramedSU2Bundle.{u} d G)
    (T : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) : oneFormMap E T q v = T q ![v] := by
  change T q (fun _ => v) = T q ![v]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

private theorem smooth_one_form_tangent_evaluation
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          (⟨z.proj, oneFormMap E T z.proj z.snd⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT z
  let P := ASDGeometry.Complement G
  let q := z.proj
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) q
  let f := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let c (t : TangentBundle (𝓡 4) P) := (e t).2
  let Y (i : Fin 4) (x : P) :=
    nativeChartCoordinateField (𝓡 4) q (b i) x
  let a (i : Fin 4) (x : P) :=
    (f ⟨x, oneFormMap E T x (Y i x)⟩).2
  have hz : z ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ q)
  have hproj : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) P => t.proj) z := Bundle.contMDiffAt_proj _
  have hc : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞ c z :=
    ((e.contMDiffOn (IB := 𝓡 4) (n := ∞) z hz).contMDiffAt (e.open_source.mem_nhds hz)).snd
  have ha (i : Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ (a i) q := by
    apply (Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDAdjoint.Fiber E) q).mp
    have h := chartComponent_smoothAt E J T hT q (fun _ : Fin 1 => i)
    exact h.congr_of_eventuallyEq (.of_forall (fun x => by rfl))
  have hs : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun t : TangentBundle (𝓡 4) P => ∑ i : Fin 4, (c t) i • a i t.proj) z := by
    apply contMDiffAt_finsetSum
    intro i _
    have hc' : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => (c t) i) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.contMDiffAt).comp z hc
    have ha' : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
        (fun t : TangentBundle (𝓡 4) P => a i t.proj) z :=
      (ha i).comp z (f := fun t : TangentBundle (𝓡 4) P => t.proj) hproj
    exact hc'.smul ha'
  apply (f.contMDiffAt_iff (IB := 𝓡 4)
    (f.mem_source.mpr (mem_baseSet_trivializationAt _ _ q))).mpr
  refine ⟨hproj, hs.congr_of_eventuallyEq ?_⟩
  have hf : q ∈ f.baseSet := mem_baseSet_trivializationAt _ _ q
  have hfo : IsOpen ((fun t : TangentBundle (𝓡 4) P => t.proj) ⁻¹' f.baseSet) :=
    f.open_baseSet.preimage (FiberBundle.continuous_proj _ _)
  filter_upwards [e.open_source.mem_nhds hz, hfo.mem_nhds hf] with t ht hft
  have hf' : t.proj ∈ f.baseSet := hft
  have hb := e.mem_source.mp ht
  let l := e.continuousLinearEquivAt ℝ t.proj hb
  have hcoords : c t = l t.snd := (e.continuousLinearEquivAt_apply' (R := ℝ) t ht).symm
  have hY (i : Fin 4) : Y i t.proj = l.symm (b i) := by
    rw [show l.symm (b i) = e.symmL ℝ t.proj (b i) from
      congrFun (e.symm_continuousLinearEquivAt_eq hb) _]
    have hx : t.proj ∈ (extChartAt (𝓡 4) q).source := by
      rw [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := 𝓡 4)]
      exact hb
    have hV := nativeChartCoordinateField_inverseChart (𝓡 4) q (b i)
      ((extChartAt (𝓡 4) q).map_source hx)
    change nativeChartCoordinateField (𝓡 4) q (b i)
      ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q t.proj)) = _ at hV
    rw [(extChartAt (𝓡 4) q).left_inv hx] at hV
    rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hx),
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    exact hV
  have hsum : (∑ i : Fin 4, (c t) i • Y i t.proj) = t.snd := by
    have h := congrArg l.symm (b.sum_repr (c t))
    simpa only [b, EuclideanSpace.basisFun_repr, map_sum, map_smul, hcoords, hY,
      ContinuousLinearEquiv.symm_apply_apply] using h
  simp only [a, ← f.continuousLinearMapAt_apply_of_mem (R := ℝ) hf']
  conv_lhs => rw [← hsum]
  simp only [map_sum, map_smul]


private noncomputable def endUnitary (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    E.Fiber (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℂ] SU2Model :=
  (end_unitary_read E side p hp).choose

private theorem endUnitary_apply (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (z : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) z =
      endUnitary E side p hp z :=
  (end_unitary_read E side p hp).choose_spec z

private def endMatrix (E : FramedSU2Bundle.{u} d G) (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp) →L[ℝ] Matrix2 := by
  let C := AdjointUnitaryConjugation.adjointConjugation E _ (endUnitary E side p hp)
  let L := AdjointModelIdentification.modelLinearEquiv.toLinearMap.comp C.toLinearMap
  exact SU2HilbertTrace.toMatrix.comp (LinearMap.toContinuousLinearMap L)

private theorem endMatrix_mem (E : FramedSU2Bundle.{u} d G) (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (T : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp)) :
    endMatrix E side p hp T ∈ su2 := by
  exact (SU2HilbertTrace.toActual
    (AdjointModelIdentification.modelLinearEquiv
      (AdjointUnitaryConjugation.adjointConjugation E _ (endUnitary E side p hp) T))).property

private def matrixAction (M : Matrix2) (z : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * z j)

private theorem endMatrix_action (E : FramedSU2Bundle.{u} d G) (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (T : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp))
    (z : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    matrixAction (endMatrix E side p hp T)
      (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) z) =
    ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
      (ASDAdjoint.AdjointFiber.toEnd _ T z) := by
  let q := ASDGeometry.endPoint G side p hp
  let U := endUnitary E side p hp
  let C := AdjointUnitaryConjugation.adjointConjugation E q U T
  have hM : ASDAdjoint.modelMatrix C = endMatrix E side p hp T :=
    (AdjointModelIdentification.modelLinearEquiv_full_value C).symm
  have hAct := model_action C (endMatrix E side p hp T) hM (U z)
  rw [congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q U) T] at hAct
  change U (ASDAdjoint.AdjointFiber.toEnd _ T (U.symm (U z))) =
    matrixAction (endMatrix E side p hp T) (U z) at hAct
  simp only [LinearIsometryEquiv.symm_apply_apply] at hAct
  rw [endUnitary_apply E side p hp, endUnitary_apply E side p hp]
  exact hAct.symm

private theorem endMatrix_entry (E : FramedSU2Bundle.{u} d G) (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (T : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp)) (i j : Fin 2) :
    endMatrix E side p hp T i j =
      ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
        (ASDAdjoint.AdjointFiber.toEnd _ T
          ((endUnitary E side p hp).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let U := endUnitary E side p hp
  have h := congrArg (fun w : SU2Model => w i)
    (endMatrix_action E side p hp T (U.symm (b j)))
  rw [endUnitary_apply E side p hp, U.apply_symm_apply] at h
  change (∑ k : Fin 2, endMatrix E side p hp T i k * (b j) k) = _ at h
  simpa [b, U, EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite] using h

private def sliceIncrement (E : FramedSU2Bundle.{u} d G)
    (T : ASDAdjoint.CovariantTensor E 1) (side : Bool) (r : Completion.PositiveTime) :
    TangentMatrixForm (𝓡 3) (M := Boundary K side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun x =>
    (endMatrix E side (sliceParameter side r x) (slice_off_axis G side r x)).comp
      ((oneFormMap E T (endSlice G side r x)).comp
        (mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) x))

private theorem slice_increment_smooth (E : FramedSU2Bundle.{u} d G)
    (J : ASDAdjoint.Geometry E) (T : ASDAdjoint.CovariantTensor E 1)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold;
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
      SmoothTensor ASDAdjoint.AdjointModel T)
    (side : Bool) (r : Completion.PositiveTime) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Boundary K side) => sliceIncrement E T side r z.proj z.snd) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let P := ASDGeometry.Complement G
  let B := TangentBundle (𝓡 3) (Boundary K side)
  let q (t : B) := endSlice G side r t.proj
  let v (t : B) := mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) t.proj t.snd
  let A (t : B) := oneFormMap E T (q t) (v t)
  let e := if side then E.outer else E.inner
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion G)
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hbase (t : B) : q t ∈ ep.baseSet := by
    change (q t).val ∈ e.baseSet
    let p := sliceParameter side r t.proj
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  have hread (t : B) (w : E.Fiber (q t)) :
      (ep ⟨q t, w⟩).2 = ASDReference.endCoefficient E side (q t) w := by
    cases side <;> rfl
  have hcol (t : B) (j : Fin 2) :
      ep.symmL ℂ (q t) (b j) =
        (endUnitary E side (sliceParameter side r t.proj) (slice_off_axis G side r t.proj)).symm (b j) := by
    let U := endUnitary E side (sliceParameter side r t.proj) (slice_off_axis G side r t.proj)
    apply U.injective
    change U (ep.symmL ℂ (q t) (b j)) = U (U.symm (b j))
    rw [U.apply_symm_apply, ← endUnitary_apply E side]
    change ASDReference.endCoefficient E side (q t) (ep.symmL ℂ (q t) (b j)) = _
    rw [← hread t, ep.symmL_apply (hbase t), ep.apply_mk_symm (hbase t)]
  have hq : ContMDiff (𝓡 3).tangent (𝓡 4) ∞ q := fun t =>
    (end_slice_smooth G side r _).comp t (Bundle.contMDiffAt_proj _)
  have hA : ContMDiff (𝓡 3).tangent ((𝓡 4).prod
      𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
      (fun t : B => (⟨q t, (ASDAdjoint.AdjointFiber.toEnd _ (A t)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun x : P => E.Fiber x →L[ℝ] E.Fiber x))) := by
    have ht := (end_slice_smooth G side r).contMDiff_tangentMap (m := ∞) (by simp)
    exact J.inclusion_smooth.comp ((smooth_one_form_tangent_evaluation E J T hT).comp ht)
  have heval (i j : Fin 2) : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℂ) ∞
      (fun t : B => sliceIncrement E T side r t.proj t.snd i j) := by
    intro t
    let X (s : B) := ep.symmL ℂ (q s) (b j)
    have hcolSmooth : ContMDiffAt (𝓡 3).tangent ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun s : B => (⟨q s, X s⟩ : TotalSpace SU2Model E.Fiber)) t := by
      have hpt : (q t, b j) ∈ ep.target := ep.mem_target.mpr (hbase t)
      have h := (ep.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (ep.open_target.mem_nhds hpt)
      apply (h.comp t ((hq t).prodMk contMDiffAt_const)).congr_of_eventuallyEq
      refine .of_forall (fun s => ?_)
      change (⟨q s, X s⟩ : TotalSpace SU2Model E.Fiber) =
        ep.toOpenPartialHomeomorph.symm (q s, b j)
      rw [show X s = ep.symm (q s) (b j) from ep.symmL_apply (R := ℂ) (hbase s) (b j)]
      exact ep.mk_symm (hbase s) (b j)
    let y (s : B) : TotalSpace SU2Model E.Fiber :=
      ⟨q s, ASDAdjoint.AdjointFiber.toEnd _ (A s) (X s)⟩
    have hy : ContMDiffAt (𝓡 3).tangent ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ y t :=
      (hA t).clm_bundle_apply hcolSmooth
    have hs : y t ∈ ep.source := ep.mem_source.mpr (hbase t)
    have hr := (((ep.contMDiffOn (IB := 𝓡 4) (n := ∞) (y t) hs).contMDiffAt
      (ep.open_source.mem_nhds hs)).comp t hy).snd
    let c := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
    have hc : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℂ) ∞ (fun s : B => c (ep (y s)).2) t :=
      c.contDiff.contMDiff.contMDiffAt.comp t hr
    apply hc.congr_of_eventuallyEq
    refine .of_forall (fun s => ?_)
    change sliceIncrement E T side r s.proj s.snd i j = (ep (y s)).2 i
    rw [show sliceIncrement E T side r s.proj s.snd =
      endMatrix E side (sliceParameter side r s.proj) (slice_off_axis G side r s.proj) (A s) from rfl,
      endMatrix_entry E side, show (ep (y s)).2 =
        ASDReference.endCoefficient E side (q s) (ASDAdjoint.AdjointFiber.toEnd _ (A s) (X s))
        from hread s _, show X s = _ from hcol s j]
    rfl
  apply contMDiff_pi_space.mpr
  intro i
  apply contMDiff_pi_space.mpr
  intro j
  exact heval i j

private theorem matrixAction_add (M N : Matrix2) (z : SU2Model) :
    matrixAction (M + N) z = matrixAction M z + matrixAction N z := by
  ext i
  change (∑ j : Fin 2, (M i j + N i j) * z j) =
    (∑ j : Fin 2, M i j * z j) + ∑ j : Fin 2, N i j * z j
  simp only [add_mul, Finset.sum_add_distrib]

private theorem coreConnection_apply (S : ASDSetup.Raw.{u} d ν omega)
    (a : CobordismPerturbations.ConnectionCore S) (s : ASDConfiguration.Section S.bundle)
    (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q) :
    CobordismPerturbations.coreConnection S a s q v =
      S.reference.val.val s q v +
        ASDAdjoint.AdjointFiber.toEnd _ (a.val.val q ![v]) (s q) := by
  simp only [CobordismPerturbations.coreConnection, ASDClosedGraph.coreConnection,
    ASDAdjoint.addToConnection_apply, ASDClosedGraph.coreDifference]
  change S.reference.val.val s q v + ASDAdjoint.AdjointFiber.toEnd _
      ((1 : ℝ) • a.val.val q (fun _ => v)) (s q) = _
  rw [one_smul, ← oneFormMap_apply S.bundle a.val.val q v]
  rfl

private theorem actual_core_spatial_increment (S : ASDSetup.Raw.{u} d ν omega)
    (a : CobordismPerturbations.ConnectionCore S)
    (side : Bool) (r : Completion.PositiveTime) (p : EndDomain) (hr : p.2 = r)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) (hv : v.2 = 0)
    (z : S.bundle.Fiber (ASDGeometry.endPoint S.completion side p hp)) :
    let G := S.completion
    let E := S.bundle
    let q := ASDGeometry.endPoint G side p hp
    let x := ASDGeometry.endBoundaryPoint G side p hp
    let w := ASDGeometry.endSpatialVector G side p hp v
    matrixAction (sliceIncrement E a.val.val side r x w) (ASDReference.endCoefficient E side q z) =
      ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (a.val.val q ![ASDGeometry.endVector G side p hp v]) z) := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨y,t⟩ := p
  change t = r at hr
  subst t
  dsimp only
  let x := ASDGeometry.endBoundaryPoint G side (y,r) hp
  let q := ASDGeometry.endPoint G side (y,r) hp
  let w := ASDGeometry.endSpatialVector G side (y,r) hp v
  change matrixAction
      (endMatrix E side (y,r) hp (oneFormMap E a.val.val q
        (mfderiv (𝓡 3) (𝓡 4) (endSlice G side r) x w)))
      (ASDReference.endCoefficient E side q z) = _
  rw [slice_spatial_derivative G side r (y,r) rfl hp v hv, oneFormMap_apply]
  exact endMatrix_action E side (y,r) hp _ z

/-- The literal original core connection restricts smoothly in both original end frames. -/
theorem the_original_perturbed_core_has_its_actual_end_restrictions :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ a : CobordismPerturbations.ConnectionCore S,
      ∃ R : CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S a),
        ∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val)
          (p : UnitS3 × Completion.PositiveTime), p.2 = r →
          ∀ (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
            (v : TangentSpace Completion.ambientEndModel p), v.2 = 0 →
            ∀ z : E.Fiber (ASDGeometry.endPoint G side p hp),
              let q := ASDGeometry.endPoint G side p hp
              let x := ASDGeometry.endBoundaryPoint G side p hp
              let w := ASDGeometry.endSpatialVector G side p hp v
              let Z := R.connection side r hr
              WithLp.toLp 2 (fun i => ∑ j : Fin 2,
                (Z.val x w - (S.boundary side).val x w) i j *
                  ASDReference.endCoefficient E side q z j) =
                ASDReference.endCoefficient E side q
                  (ASDAdjoint.AdjointFiber.toEnd _
                    (a.val.val q ![ASDGeometry.endVector G side p hp v]) z) := by

  intro K d ν omega S hGeom G E a
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hT : SmoothTensor ASDAdjoint.AdjointModel a.val.val := a.val.property.1
  obtain ⟨Rref, hRref⟩ :=
    OriginalASDReferenceHasItsActualPerturbedEndRestrictions.the_original_reference_has_its_actual_perturbed_end_restrictions
      S hGeom
  let Z (side : Bool) (r : Completion.PositiveTime) :
      FloerPerturbations.SmoothConnection (ASDGeometry.endKnot (K := K) side) :=
    ⟨(S.boundary side).val + sliceIncrement E a.val.val side r,
      ⟨fun x w => su2.add_mem ((S.boundary side).property.1 x w)
        (endMatrix_mem E side (sliceParameter side r x) (slice_off_axis G side r x) _),
        (S.boundary side).property.2.add (slice_increment_smooth E S.adjoint a.val.val hT side r)⟩⟩
  have hEquation (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val) :
      CobordismPerturbations.EndRestrictionRelation S (CobordismPerturbations.coreConnection S a)
        side r (Z side r) := by
    intro s hs p ht hp v hv
    let q := ASDGeometry.endPoint G side p hp
    let x := ASDGeometry.endBoundaryPoint G side p hp
    let u := ASDGeometry.endSpatialVector G side p hp v
    let w := ASDGeometry.endVector G side p hp v
    let σ := ASDReference.endSection E side s p
    let deriv := mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p v
    let B := (S.boundary side).val x u
    let C := sliceIncrement E a.val.val side r x u
    change ASDReference.endCoefficient E side q (CobordismPerturbations.coreConnection S a s q w) =
      deriv + matrixAction (B + C) σ
    have hRef := Rref.equation side r hr
    rw [hRref side r hr] at hRef
    have hRefVal : ASDReference.endCoefficient E side q (S.reference.val.val s q w) =
        deriv + matrixAction B σ := hRef s hs p ht hp v hv
    have hσ : σ = ASDReference.endCoefficient E side q (s q) := by
      change ASDReference.endSection E side s p = _
      rw [ASDReference.endSection, dite_eq_left hp]
    have hIncVal : matrixAction C σ =
        ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (a.val.val q ![w]) (s q)) := by
      rw [hσ]
      exact actual_core_spatial_increment S a side r p ht hp v hv (s q)
    rw [coreConnection_apply, endUnitary_apply]
    rw [map_add, ← endUnitary_apply, ← endUnitary_apply, hRefVal, ← hIncVal, matrixAction_add, add_assoc]
  let R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a) :=
    { connection := fun side r _ => Z side r
      equation := hEquation
      unique := fun side r hr B hB =>
        restriction_connection_unique S side r (CobordismPerturbations.coreConnection S a)
          B (Z side r) hB (hEquation side r hr) }
  refine ⟨R, ?_⟩
  intro side r hr p ht hp v hv z
  change matrixAction
      (((S.boundary side).val (ASDGeometry.endBoundaryPoint G side p hp)
          (ASDGeometry.endSpatialVector G side p hp v) +
        sliceIncrement E a.val.val side r (ASDGeometry.endBoundaryPoint G side p hp)
          (ASDGeometry.endSpatialVector G side p hp v)) -
        (S.boundary side).val (ASDGeometry.endBoundaryPoint G side p hp)
          (ASDGeometry.endSpatialVector G side p hp v))
      (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) z) = _
  rw [add_comm, add_sub_cancel_right]
  exact actual_core_spatial_increment S a side r p ht hp v hv z

#print axioms the_original_perturbed_core_has_its_actual_end_restrictions

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

