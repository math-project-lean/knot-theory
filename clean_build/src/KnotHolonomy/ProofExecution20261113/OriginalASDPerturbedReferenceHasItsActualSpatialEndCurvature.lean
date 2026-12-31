import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

noncomputable section
open Bundle Function Manifold Set Filter ContinuousLinearMap
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
universe u


open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private smooth_test_through coordinateConnection coordinateCurvature coordinate_cartan_of_germs from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth originalConnection_contMDiffOn_of_global from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private complementInclusionInvertible openEndEmbedding openEndImmersion
  open_immersion_has_invertible_differential from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

private abbrev EndDomain := UnitS3 × Completion.PositiveTime
private abbrev EndCoordinates := Model 3 × ℝ

private abbrev Column := Fin 2 → ℂ

private def fromColumn : Column →L[ℝ] SU2Model :=
  (WithLp.linearEquiv 2 ℝ Column).symm.toLinearMap.toContinuousLinearMap

private def toColumn : SU2Model →L[ℝ] Column :=
  (WithLp.linearEquiv 2 ℝ Column).toLinearMap.toContinuousLinearMap

private def columnAction : Matrix2 →L[ℝ] Column →L[ℝ] Column :=
  LinearMap.toContinuousLinearMap {
    toFun A := ((A.mulVecLin).restrictScalars ℝ).toContinuousLinearMap
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.add_mulVec A B v
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.smul_mulVec r A v }

private def modelAction : Matrix2 →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  (toColumn.precomp SU2Model).comp
    ((ContinuousLinearMap.compL ℝ Column Column SU2Model fromColumn).comp columnAction)

private theorem modelAction_apply (A : Matrix2) (z : SU2Model) :
    modelAction A z = WithLp.toLp 2 (fun i => ∑ j : Fin 2, A i j * z j) := rfl

private theorem modelAction_mul (A B : Matrix2) :
    modelAction (A * B) = (modelAction A).comp (modelAction B) := by
  apply ContinuousLinearMap.ext
  intro z
  change WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp z) =
    WithLp.toLp 2 (A *ᵥ (B *ᵥ WithLp.ofLp z))
  rw [Matrix.mulVec_mulVec]

private def actionCoefficient (B : EndCoordinates →L[ℝ] Matrix2) :
    EndCoordinates →L[ℝ] SU2Model →L[ℝ] SU2Model := modelAction.comp B

private theorem modelCartan (B : EndCoordinates → EndCoordinates →L[ℝ] Matrix2)
    (x v w : EndCoordinates) (hB : DifferentiableAt ℝ B x) :
    coordinateCurvature (fun y => actionCoefficient (B y)) x v w =
      modelAction (matrixFormCurvature B x v w) := by
  have hConst : DifferentiableAt ℝ (fun _ : EndCoordinates => modelAction) x := differentiableAt_const _
  have hD (r t : EndCoordinates) :
      fderiv ℝ (fun y => actionCoefficient (B y)) x r t = modelAction (fderiv ℝ B x r t) := by
    unfold actionCoefficient
    rw [fderiv_clm_comp hConst hB]
    simp [ContinuousLinearMap.comp_apply]
  unfold coordinateCurvature matrixFormCurvature
  rw [hD v w, hD w v]
  simp only [actionCoefficient, ContinuousLinearMap.comp_apply, map_sub, map_add, modelAction_mul]
  abel

section EndMaps
variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)

include G in
private theorem endOffAxis_iff (side : Bool) (p : EndDomain) :
    ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) ↔
      p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := by
  have h : ASDGeometry.openEndMap (d := disk) side ⁻¹' range (Completion.surfaceMap disk) =
      {x | x.1 ∈ range (ASDGeometry.endKnot (K := K) side)} := by
    cases side
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.innerOpenEnd_surface_preimage
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.outerOpenEnd_surface_preimage
  change p ∉ ASDGeometry.openEndMap (d := disk) side ⁻¹' range (Completion.surfaceMap disk) ↔ _
  rw [h]
  rfl

private def endPointExt (side : Bool) (base : ASDGeometry.Complement G) (p : EndDomain) :
    ASDGeometry.Complement G := by
  classical
  exact if hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)
    then ASDGeometry.endPoint G side p hp else base

private theorem endPointExt_eq (side : Bool) (base : ASDGeometry.Complement G) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    endPointExt G side base p = ASDGeometry.endPoint G side p hp := by
  simp [endPointExt, hp]

include G in
private theorem endOffAxis_open (side : Bool) : IsOpen {p : EndDomain |
    ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)} :=
  G.surfaceClosed.isOpen_compl.preimage (openEndEmbedding G side).continuous

private theorem endPointExt_lift (side : Bool) (base : ASDGeometry.Complement G) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ endPointExt G side base)
      =ᶠ[𝓝 p] ASDGeometry.openEndMap (d := disk) side := by
  filter_upwards [(endOffAxis_open G side).mem_nhds hp] with y hy
  change (endPointExt G side base y).val = ASDGeometry.openEndMap (d := disk) side y
  rw [endPointExt_eq G side base y hy]
  rfl

private theorem endPointExt_smooth (side : Bool) (base : ASDGeometry.Complement G) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ (endPointExt G side base) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen (endPointExt G side base) p).mp
  exact ((openEndImmersion G side).isImmersionAt p).contMDiffAt.congr_of_eventuallyEq
    (endPointExt_lift G side base p hp)

private theorem endPointExt_derivative (side : Bool) (base : ASDGeometry.Complement G) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (endPointExt G side base) p v =
      ASDGeometry.endVector G side p hp v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  let q := ASDGeometry.endPoint G side p hp
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt (by simp)
  have hφ := (endPointExt_smooth G side base p hp).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (x := p) (y := q) hinc hφ (endPointExt_eq G side base p hp) v
  rw [(endPointExt_lift G side base p hp).mfderiv_eq] at h
  exact ((complementInclusionInvertible G q).inverse_apply_eq.mpr h).symm

private theorem endVector_congr (side : Bool) (p r : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk))
    (h : p = r) (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.endVector G side p hp v = ASDGeometry.endVector G side r hr v := by
  subst r
  rfl

private theorem endSpatialVector_congr (side : Bool) (p r : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk))
    (h : p = r) (v : TangentSpace Completion.ambientEndModel p) :
    ASDGeometry.endSpatialVector G side p hp v = ASDGeometry.endSpatialVector G side r hr v := by
  subst r
  rfl

end EndMaps


private def spatialPoint {K : Representative} (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (p : EndDomain) :
    Complement (ASDGeometry.endKnot (K := K) side) := by
  classical
  exact if h : p.1 ∉ range (ASDGeometry.endKnot (K := K) side) then ⟨p.1, h⟩ else a

private theorem spatialPoint_contMDiffAt {K : Representative} (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (p : EndDomain)
    (hp : p.1 ∉ range (ASDGeometry.endKnot (K := K) side)) :
    ContMDiffAt Completion.ambientEndModel (𝓡 3) ∞ (spatialPoint side a) p := by
  have hW : IsOpen (range (ASDGeometry.endKnot (K := K) side))ᶜ :=
    (image_isClosed (ASDGeometry.endKnot (K := K) side)).isOpen_compl
  have hEq : ((Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3)
      ∘ spatialPoint side a) =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hp)] with y hy
    change y.1 ∉ range (ASDGeometry.endKnot (K := K) side) at hy
    simp [spatialPoint, hy]
  apply (ContMDiffAt.subtypeVal_comp_iff (complementOpen (ASDGeometry.endKnot (K := K) side))
    (spatialPoint side a) p).mp
  exact contMDiff_fst.contMDiffAt.congr_of_eventuallyEq hEq

set_option linter.style.haveILetI false in
private theorem end_spatial_derivative
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel (𝓡 3) (spatialPoint side
      (ASDGeometry.endBoundaryPoint G side p hp)) p v =
      ASDGeometry.endSpatialVector G side p hp v := by
  let B := ASDGeometry.endKnot (K := K) side
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let proj := spatialPoint side a
  let inc : Complement B → UnitS3 := Subtype.val
  have hproj : proj p = a := by
    apply Subtype.ext
    change ((spatialPoint side a p : UnitS3)) = p.1
    unfold spatialPoint
    have ha : p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := a.property
    rw [dite_eq_left ha]
  have hW := (image_isClosed B).isOpen_compl
  have hh : inc ∘ proj =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds a.property)] with x hx
    change x.1 ∉ range (ASDGeometry.endKnot (K := K) side) at hx
    change ((spatialPoint side a x : UnitS3)) = x.1
    unfold spatialPoint
    rw [dite_eq_left hx]
  have hImm₀ : IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡 3) ∞ inc a :=
    IsImmersionAtOfComplement.of_opens (complementOpen B) a
  have hImm := hImm₀.isImmersionAt
  have hInv := open_immersion_has_invertible_differential inc
    hW.isOpenEmbedding_subtypeVal a hImm
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc a :=
    (hImm.contMDiffAt).mdifferentiableAt (by simp)
  have hv := mfderiv_comp_apply_of_eq (x := p) (y := a) hInc
    ((spatialPoint_contMDiffAt side a p a.property).mdifferentiableAt (by simp)) hproj v
  rw [hh.mfderiv_eq, mfderiv_fst] at hv
  change v.1 = mfderiv (𝓡 3) (𝓡 3) inc a
    (mfderiv Completion.ambientEndModel (𝓡 3) proj p v) at hv
  exact (hInv.inverse_apply_eq.mpr hv).symm




private theorem spatialCoefficient_local {K : Representative}
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K)
    (ψ : EndCoordinates → Complement K) (y : EndCoordinates)
    (hy : ψ y ∈ (extChartAt (𝓡 3) a).source)
    (hψ : ContMDiffAt 𝓘(ℝ, EndCoordinates) (𝓡 3) ∞ ψ y) :
    coordinatePullback (𝓡 3) A ψ y =
      pullbackForm ((extChartAt (𝓡 3) a) ∘ ψ) (complementChartForm K A a) y := by
  let c := extChartAt (𝓡 3) a
  let χ : EndCoordinates → Model 3 := c ∘ ψ
  have hSmooth := (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
    (by simpa only [extChartAt_source] using hy)).comp y hψ
  have hφ : DifferentiableAt ℝ χ y :=
    ((contMDiffAt_iff_contDiffAt).mp hSmooth).differentiableAt (by simp)
  have hInv := (complementChartInverse_contMDiffAt K a (c.map_source hy)).mdifferentiableAt (by simp)
  have hLocal : c.symm ∘ χ =ᶠ[𝓝 y] ψ := by
    filter_upwards [hψ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hy)] with z hz
    exact c.left_inv hz
  calc
    _ = coordinatePullback (𝓡 3) A (c.symm ∘ χ) y :=
      (coordinatePullback_congr_of_eventuallyEq (𝓡 3) A hLocal).symm
    _ = _ := coordinatePullback_comp (𝓡 3) A _ _ y hInv hφ

private theorem referenceSpatialCurvature
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : EndDomain) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
      (v w : TangentSpace Completion.ambientEndModel p)
      (z : E.Fiber (ASDGeometry.endPoint G side p hp)),
      let q := ASDGeometry.endPoint G side p hp
      ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (F q ![ASDGeometry.endVector G side p hp v,
          ASDGeometry.endVector G side p hp w]) z) =
        modelAction (complementCurvature (ASDGeometry.endKnot (K := K) side) (S.boundary side).val
          (ASDGeometry.endBoundaryPoint G side p hp)
          (ASDGeometry.endSpatialVector G side p hp v)
          (ASDGeometry.endSpatialVector G side p hp w)) (ASDReference.endCoefficient E side q z) := by
  intro G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := originalFiberSmooth E
  classical
  intro side p ht hp v w z
  let P := ASDGeometry.Complement G
  let I := Completion.ambientEndModel
  let I₀ := 𝓘(ℝ, EndCoordinates)
  let pchart := extChartAt I p
  let η : EndCoordinates → EndDomain := pchart.symm
  let x : EndCoordinates := pchart p
  let q := ASDGeometry.endPoint G side p hp
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let k := ASDGeometry.endKnot (K := K) side
  let A := S.reference.val.val
  let b := (S.boundary side).val
  let spatial := spatialPoint side a
  let ψ : EndCoordinates → Complement k := spatial ∘ η
  let φ : EndCoordinates → P := endPointExt G side q ∘ η
  let c := extChartAt (𝓡 3) a
  let χ : EndCoordinates → Model 3 := c ∘ ψ
  let B := coordinatePullback (𝓡 3) b ψ
  let B₀ := complementChartForm k b a
  let Γ := fun y => actionCoefficient (B y)
  let uη (y : EndCoordinates) (u : EndCoordinates) := mfderiv I₀ I η y u
  let pull := _root_.VectorField.mpullback I₀ (𝓡 4) φ
  let read (s : ASDAdjoint.OriginalSection E) := ASDReference.endSection E side s ∘ η
  have hx : x ∈ pchart.target := mem_extChartAt_target p
  have hηp : η x = p := pchart.left_inv (mem_extChartAt_source p)
  have hηAt (y : EndCoordinates) (hy : y ∈ pchart.target) : ContMDiffAt I₀ I ∞ η y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p) y hy).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)
  have hηInv (y : EndCoordinates) (hy : y ∈ pchart.target) : (mfderiv I₀ I η y).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hy
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  obtain ⟨D, hD⟩ :=
    (OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S).1
  have hφq : φ x = q := by
    change endPointExt G side q (η x) = q
    rw [hηp, endPointExt_eq G side q p hp]
  have hGood {r : EndDomain} (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      r.1 ∉ range k := (endOffAxis_iff G side r).mp hr
  have hSpatial (r : EndDomain)
      (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      spatial r = ASDGeometry.endBoundaryPoint G side r hr := by
    apply Subtype.ext
    change (spatialPoint side a r).val = r.1
    unfold spatialPoint
    rw [dite_eq_left (hGood hr)]
  have hψa : ψ x = a := by
    change spatial (η x) = a
    rw [hηp, hSpatial p hp]
  have hAtφ (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk)) :
      ContMDiffAt I₀ (𝓡 4) ∞ φ y :=
    (endPointExt_smooth G side q (η y) hr).comp y (hηAt y hy)
  have hAtψ (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk)) :
      ContMDiffAt I₀ (𝓡 3) ∞ ψ y :=
    (spatialPoint_contMDiffAt side a (η y) (hGood hr)).comp y (hηAt y hy)
  have hDφ (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk))
      (r : EndCoordinates) : mfderiv I₀ (𝓡 4) φ y r =
        ASDGeometry.endVector G side (η y) hr (uη y r) := by
    have h := mfderiv_comp y ((endPointExt_smooth G side q (η y) hr).mdifferentiableAt (by simp))
      ((hηAt y hy).mdifferentiableAt (by simp))
    change mfderiv I₀ (𝓡 4) φ y =
      (mfderiv I (𝓡 4) (endPointExt G side q) (η y)).comp (mfderiv I₀ I η y) at h
    have hv := DFunLike.congr_fun h (show TangentSpace I₀ y from r)
    exact hv.trans (endPointExt_derivative G side q (η y) hr (uη y r))
  have hInvφ (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk)) :
      (mfderiv I₀ (𝓡 4) φ y).IsInvertible := by
    obtain ⟨L, hL⟩ := hηInv y hy
    refine ⟨L.trans (D side (η y) hr), ?_⟩
    apply ContinuousLinearMap.ext
    intro r
    have hv := DFunLike.congr_fun hL r
    change L r = uη y r at hv
    change D side (η y) hr (L r) = mfderiv I₀ (𝓡 4) φ y r
    rw [hv]
    exact (hD side (η y) hr (uη y r)).trans (hDφ y hy hr r).symm
  have hPush (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk))
      (X : ASDConfiguration.VectorField (G := G)) :
      ASDGeometry.endVector G side (η y) hr (uη y (pull X y)) = X (φ y) := by
    rw [← hDφ y hy hr]
    exact (hInvφ y hy hr).self_apply_inverse _
  have hDψ (y : EndCoordinates) (hy : y ∈ pchart.target)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk))
      (r : EndCoordinates) : mfderiv I₀ (𝓡 3) ψ y r =
        ASDGeometry.endSpatialVector G side (η y) hr (uη y r) := by
    have h := mfderiv_comp y ((spatialPoint_contMDiffAt side a (η y) (hGood hr)).mdifferentiableAt (by simp))
      ((hηAt y hy).mdifferentiableAt (by simp))
    change mfderiv I₀ (𝓡 3) ψ y =
      (mfderiv I (𝓡 3) spatial (η y)).comp (mfderiv I₀ I η y) at h
    have hv := DFunLike.congr_fun h (show TangentSpace I₀ y from r)
    have ha (r : EndDomain) (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
        mfderiv I (𝓡 3) (spatialPoint side a) r =
          mfderiv I (𝓡 3) (spatialPoint side (ASDGeometry.endBoundaryPoint G side r hr)) r := by
      apply Filter.EventuallyEq.mfderiv_eq
      filter_upwards [(endOffAxis_open G side).mem_nhds hr] with t hT
      have ht : t.1 ∉ range (ASDGeometry.endKnot (K := K) side) := hGood hT
      simp only [spatialPoint, dite_eq_left ht]
    calc
      mfderiv I₀ (𝓡 3) ψ y r = mfderiv I (𝓡 3) spatial (η y) (uη y r) := hv
      _ = mfderiv I (𝓡 3) (spatialPoint side (ASDGeometry.endBoundaryPoint G side (η y) hr))
          (η y) (uη y r) := congrArg (fun L => L (uη y r)) (ha (η y) hr)
      _ = _ := end_spatial_derivative side (η y) hr (uη y r)
  have hrx : ASDGeometry.openEndMap (d := disk) side (η x) ∉ range (Completion.surfaceMap disk) := by
    rwa [hηp]
  have hLong : IsOpen {r : EndDomain | 1 < r.2.val} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have htx : 1 < (η x).2.val := by rwa [hηp]
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ pchart.target ∧ 1 < (η y).2.val ∧
      ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx,
      (hηAt x hx).continuousAt.preimage_mem_nhds (hLong.mem_nhds htx),
      (hηAt x hx).continuousAt.preimage_mem_nhds ((endOffAxis_open G side).mem_nhds hrx)] with y hy hty hry
    exact ⟨hy, hty, hry⟩
  have hψx := hAtψ x hx hrx
  have hSourcex : ψ x ∈ c.source := by rw [hψa]; exact mem_extChartAt_source a
  have hNearSource : ∀ᶠ y in 𝓝 x, ψ y ∈ c.source :=
    hψx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hSourcex)
  have hBLoc : B =ᶠ[𝓝 x] pullbackForm χ B₀ := by
    filter_upwards [hNear, hNearSource] with y hy hs
    exact spatialCoefficient_local b a ψ y hs (hAtψ y hy.1 hy.2.2)
  have hχSmooth : ContDiffAt ℝ ∞ χ x := by
    apply (contMDiffAt_iff_contDiffAt).mp
    exact (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
      (by simpa only [c, extChartAt_source] using hSourcex)).comp x hψx
  have hB₀ : DifferentiableAt ℝ B₀ (χ x) :=
    (complementChartForm_contDiffAt k b (S.boundary side).property.2 a (c.map_source hSourcex)).differentiableAt (by simp)
  have hBDiff : DifferentiableAt ℝ B x :=
    (pullbackForm_differentiableAt χ B₀ x hB₀ (hχSmooth.of_le (by simp))).congr_of_eventuallyEq hBLoc
  have hConst : DifferentiableAt ℝ (fun _ : EndCoordinates => modelAction) x := differentiableAt_const _
  have hΓDiff : DifferentiableAt ℝ Γ x := hConst.clm_comp hBDiff
  have hχx : χ x = c a := congrArg (fun t => c t) hψa
  have hCurv (u₁ u₂ : EndCoordinates) : matrixFormCurvature B x u₁ u₂ =
      matrixFormCurvature B₀ (c a) (fderiv ℝ χ x u₁) (fderiv ℝ χ x u₂) := by
    rw [matrixFormCurvature_congr_of_eventuallyEq hBLoc, matrixFormCurvature_pullback χ B₀ x u₁ u₂ hB₀
      (hχSmooth.of_le (by simp)), hχx]


  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  letI : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  have hLin : e.IsLinear ℂ := by dsimp only [e]; split <;> infer_instance
  letI := hLin
  have hBase (r : EndDomain) : ASDGeometry.openEndMap (d := disk) side r ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨(r.1, Completion.positiveTimeToEndTime r.2), rfl⟩
    · exact E.outer_end ⟨(r.1, Completion.positiveTimeToEndTime r.2), rfl⟩
  have hCoords (r : P) (t : E.Fiber r) :
      ASDReference.endCoefficient E side r t = (ep ⟨r, t⟩).2 := by
    cases side <;> rfl
  have hReadValue (s : ASDAdjoint.OriginalSection E) (r : EndDomain)
      (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      ASDReference.endSection E side s r =
        ASDReference.endCoefficient E side (endPointExt G side q r) (s (endPointExt G side q r)) := by
    unfold ASDReference.endSection
    rw [dite_eq_left hr, endPointExt_eq G side q r hr]
  have hReadSmooth (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (r : EndDomain)
      (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      ContMDiffAt I 𝓘(ℝ, SU2Model) ∞ (ASDReference.endSection E side s) r := by
    have hBaseR : endPointExt G side q r ∈ ep.baseSet := by
      rw [endPointExt_eq G side q r hr]
      exact hBase r
    have hFrame := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hBaseR).mp (hs (endPointExt G side q r))
    apply (hFrame.comp r (endPointExt_smooth G side q r hr)).congr_of_eventuallyEq
    filter_upwards [(endOffAxis_open G side).mem_nhds hr] with j hj
    exact (hReadValue s j hj).trans (hCoords _ _)
  have hReadConnection (y : EndCoordinates) (hy : y ∈ pchart.target) (hry : 1 < (η y).2.val)
      (hr : ASDGeometry.openEndMap (d := disk) side (η y) ∉ range (Completion.surfaceMap disk))
      (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (X : ASDConfiguration.VectorField (G := G)) :
      read (fun r => A s r (X r)) y = coordinateConnection Γ (pull X) (read s) y := by
    have hre := hGeom.ends side s hs (η y) hry hr (uη y (pull X y))
    have hRel : φ y = ASDGeometry.endPoint G side (η y) hr := endPointExt_eq G side q (η y) hr
    have hv := hPush y hy hr X
    rw [hRel] at hv
    rw [hv] at hre
    have hDread := mvfderiv_comp_apply y ((hReadSmooth s hs (η y) hr).mdifferentiableAt (by simp))
      ((hηAt y hy).mdifferentiableAt (by simp)) (pull X y)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hDread
    change fderiv ℝ (read s) y (pull X y) =
      mvfderiv I (ASDReference.endSection E side s) (η y) (uη y (pull X y)) at hDread
    have hAread : B y (pull X y) =
        b (ASDGeometry.endBoundaryPoint G side (η y) hr)
          (ASDGeometry.endSpatialVector G side (η y) hr (uη y (pull X y))) := by
      change b (ψ y) (mfderiv I₀ (𝓡 3) ψ y (pull X y)) = _
      rw [hDψ y hy hr, show ψ y = _ from hSpatial (η y) hr]
    change ASDReference.endSection E side (fun r => A s r (X r)) (η y) = _
    rw [hReadValue _ (η y) hr, endPointExt_eq G side q (η y) hr]
    rw [coordinateConnection, hDread]
    change _ = mvfderiv I (ASDReference.endSection E side s) (η y) (uη y (pull X y)) +
      modelAction (B y (pull X y)) (ASDReference.endSection E side s (η y))
    rw [hAread, modelAction_apply]
    exact hre
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q
    (ASDGeometry.endVector G side p hp v)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q
    (ASDGeometry.endVector G side p hp w)
  obtain ⟨s, hs, hsq⟩ := smooth_test_through (F := SU2Model) (E := E.Fiber) q z
  let sX : ASDAdjoint.OriginalSection E := fun r => A s r (X r)
  let sY : ASDAdjoint.OriginalSection E := fun r => A s r (Y r)
  let br := _root_.VectorField.mlieBracket (𝓡 4) X Y
  have hPart (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothOriginalSection E (fun r => A s r (Z r)) := by
    have hA := originalConnection_contMDiffOn_of_global E A S.reference.val.property univ isOpen_univ
    have hAs := hA.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    intro r
    exact ((hAs r (mem_univ r)).contMDiffAt univ_mem).clm_bundle_apply (hZ r)
  have hReadX : read sX =ᶠ[𝓝 x] coordinateConnection Γ (pull X) (read s) := by
    filter_upwards [hNear] with y hy
    exact hReadConnection y hy.1 hy.2.1 hy.2.2 s hs X
  have hReadY : read sY =ᶠ[𝓝 x] coordinateConnection Γ (pull Y) (read s) := by
    filter_upwards [hNear] with y hy
    exact hReadConnection y hy.1 hy.2.1 hy.2.2 s hs Y
  have hAtφx := hAtφ x hx hrx
  have hInvφx := hInvφ x hx hrx
  have hPullDiff (X : ASDConfiguration.VectorField (G := G)) (hX : ASDConfiguration.SmoothVectorField X) :
      DifferentiableAt ℝ (pull X) x := by
    have h := (hX (φ x)).mpullback_vectorField_preimage hAtφx hInvφx (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp h).differentiableAt (by simp)
  have hBracket : pull br x = _root_.VectorField.lieBracket ℝ (pull X) (pull Y) x := by
    letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) P := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have h := _root_.VectorField.mpullback_mlieBracket (I := I₀) (I' := 𝓡 4)
      ((hX (φ x)).mdifferentiableAt (by simp)) ((hY (φ x)).mdifferentiableAt (by simp)) hAtφx
      (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    convert h using 1
    change _ = _root_.VectorField.mlieBracketWithin I₀ (pull X) (pull Y) univ x
    rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
  have hSmoothRead : ContDiffAt ℝ ∞ (read s) x :=
    (contMDiffAt_iff_contDiffAt).mp ((hReadSmooth s hs (η x) hrx).comp x (hηAt x hx))
  have hCartan := coordinate_cartan_of_germs Γ (pull X) (pull Y) (pull br) (read s)
    (read sX) (read sY) x hΓDiff (hPullDiff X hX) (hPullDiff Y hY) hSmoothRead hReadX hReadY hBracket
  rw [← hReadConnection x hx htx hrx sY (hPart Y hY) X,
    ← hReadConnection x hx htx hrx sX (hPart X hX) Y,
    ← hReadConnection x hx htx hrx s hs br] at hCartan
  have hPhysical (t : ASDAdjoint.OriginalSection E) : read t x =
      ASDReference.endCoefficient E side q (t q) := by
    change ASDReference.endSection E side t (η x) = _
    rw [hηp, hReadValue t p hp, endPointExt_eq G side q p hp]
  have hVelocity (V : ASDConfiguration.VectorField (G := G))
      (t : TangentSpace I p) (hVq : V q = ASDGeometry.endVector G side p hp t) :
      uη x (pull V x) = t := by
    apply (D side p hp).injective
    simp only [hD]
    calc
      ASDGeometry.endVector G side p hp (uη x (pull V x)) =
          ASDGeometry.endVector G side (η x) hrx (uη x (pull V x)) :=
        (endVector_congr G side (η x) p hrx hp hηp (uη x (pull V x))).symm
      _ = V (φ x) := hPush x hx hrx V
      _ = _ := by rw [hφq, hVq]
  have hU₁ := hVelocity X v hXq
  have hU₂ := hVelocity Y w hYq
  have hχDeriv (r : EndCoordinates) : fderiv ℝ χ x r =
      chartVelocity k a a (ASDGeometry.endSpatialVector G side p hp (uη x r)) := by
    have hc := (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
      (by simpa only [c, extChartAt_source] using hSourcex)).mdifferentiableAt (by simp)
    have h := mvfderiv_comp_apply x hc (hψx.mdifferentiableAt (by simp)) r
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at h
    change fderiv ℝ χ x r = chartVelocity k a (ψ x) (mfderiv I₀ (𝓡 3) ψ x r) at h
    rw [hDψ x hx hrx, hψa] at h
    exact h.trans (congrArg (chartVelocity k a a)
      (endSpatialVector_congr G side (η x) p hrx hp hηp (uη x r)))
  let L := e.continuousLinearEquivAt ℂ q.val (hBase p)
  have hL (t : E.Fiber q) : ASDReference.endCoefficient E side q t = L t := by
    cases side <;> rfl
  have hAct := hF X Y s hX hY hs q
  have hEnd := congrArg (fun t : E.Fiber q => L t) hAct
  rw [ASDClosedGraph.nativeCurvatureAction, map_sub, map_sub] at hEnd
  simp only [hPhysical] at hCartan
  simp only [hL] at hCartan
  rw [hCartan, modelCartan B x (pull X x) (pull Y x) hBDiff,
    hCurv, hχDeriv, hχDeriv, hU₁, hU₂, ← complementCurvature_apply] at hEnd
  rw [hXq, hYq, hsq] at hEnd
  change ASDReference.endCoefficient E side q
    (ASDAdjoint.AdjointFiber.toEnd _ (F q ![ASDGeometry.endVector G side p hp v,
      ASDGeometry.endVector G side p hp w]) z) =
    modelAction (complementCurvature k b a (ASDGeometry.endSpatialVector G side p hp v)
      (ASDGeometry.endSpatialVector G side p hp w)) (ASDReference.endCoefficient E side q z)
  simpa only [hL] using hEnd.symm


/-- The original reference curvature has its literal spatial boundary readout on each long end. -/
theorem the_original_perturbed_reference_has_its_actual_spatial_end_curvature :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions →
      let G := S.completion
      let E := S.bundle
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∃ Fref : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
        (∀ F' : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = Fref) ∧
        ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
          (v w : TangentSpace Completion.ambientEndModel p)
          (z : E.Fiber (ASDGeometry.endPoint G side p hp)),
          let q := ASDGeometry.endPoint G side p hp
          let curv := KnotHolonomy.Dots.Development.ManifoldConnections.complementCurvature
            (ASDGeometry.endKnot (K := K) side) (S.boundary side).val
            (ASDGeometry.endBoundaryPoint G side p hp)
            (ASDGeometry.endSpatialVector G side p hp v)
            (ASDGeometry.endSpatialVector G side p hp w)
          ASDReference.endCoefficient E side q
            (ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![ASDGeometry.endVector G side p hp v,
              ASDGeometry.endVector G side p hp w]) z) =
            WithLp.toLp 2 (fun i => ∑ j : Fin 2, curv i j * ASDReference.endCoefficient E side q z j) := by
  intro K disk ν omega S hGeom
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨Fref, hFref, hUnique, _⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  refine ⟨Fref, hFref, hUnique, ?_⟩
  intro side p ht hp v w z
  simpa only [modelAction_apply] using referenceSpatialCurvature S hGeom Fref hFref side p ht hp v w z


#print axioms the_original_perturbed_reference_has_its_actual_spatial_end_curvature

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
