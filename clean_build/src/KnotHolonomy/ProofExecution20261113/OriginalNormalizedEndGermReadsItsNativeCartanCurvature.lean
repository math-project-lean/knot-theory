import KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113
open OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
open B2853NativeDeterminantFrame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice sliceParameter from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private endOffAxis_iff modelAction modelAction_apply modelAction_mul from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private openEndEmbedding from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private originalFiberSmooth originalConnection_contMDiffOn_of_global
  smoothOriginalSection_surjective_at complex_smul_section_at constantCLM_mvfderiv from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private restrictedFrame_forward_smoothAt from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private coordinateBasis₂ basis₂_linear_read from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private smooth_test_through directional_in_local_coordinates coordinateConnection coordinateCurvature
  coordinate_cartan_of_germs from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

universe u

private abbrev FrameOp : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM

private theorem action_eq_frameOp (M : Matrix2) (v : SU2Model) :
    modelAction M v = FrameOp M v := by
  rw [modelAction_apply]
  rfl

private theorem cartan_action {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X →L[ℝ] Matrix2) (x v w : X) (hT : DifferentiableAt ℝ T x) :
    coordinateCurvature (fun y => modelAction.comp (T y)) x v w =
      modelAction (matrixFormCurvature T x v w) := by
  have hD (r t : X) :
      fderiv ℝ (fun y => modelAction.comp (T y)) x r t =
        modelAction (fderiv ℝ T x r t) := by
    rw [fderiv_clm_comp (differentiableAt_const (c := modelAction)) hT]
    simp [ContinuousLinearMap.comp_apply]
  unfold coordinateCurvature matrixFormCurvature
  rw [hD v w, hD w v]
  simp only [ContinuousLinearMap.comp_apply, map_sub, map_add, modelAction_mul]
  abel

section Native
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

private theorem local_cut_connection :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := originalFiberSmooth E
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G)
      (χ : ASDGeometry.Complement G → ℝ) (s : ASDConfiguration.Section E)
      (q : ASDGeometry.Complement G),
      q ∈ complementFrameDomain E a →
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) →
      χ =ᶠ[𝓝 q] (fun _ => 1) →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun z => (⟨z, s z⟩ : TotalSpace SU2Model E.Fiber)) (complementFrameDomain E a) →
      ∀ v : TangentSpace (𝓡 4) q,
        restrictedFrame E a q (A.val.val s q v) =
          mvfderiv (𝓡 4) (fun z => restrictedFrame E a z (s z)) q v +
            modelAction (cutColumnMatrix E a χ A q v) (restrictedFrame E a q (s q)) := by
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  intro A a χ s q hq hχ hPlateau hs v
  classical
  let P := ASDGeometry.Complement G
  let read : P → SU2Model := fun z => restrictedFrame E a z (s z)
  let W := complementFrameDomain E a
  have hW : IsOpen W := complementFrameDomain_open E a
  have hRead (z : P) (hz : z ∈ W) : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ read z :=
    restrictedFrame_forward_smoothAt E a z hz s ((hs z hz).contMDiffAt (hW.mem_nhds hz))
  have hr := hRead q hq
  -- The bump extends the scalar coefficients for the globally smooth Leibniz law;
  -- it leaves the original section unchanged on the actual plateau germ.
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hW.mem_nhds hq)
  let L (j : Fin 2) : SU2Model →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) j
  let f (j : Fin 2) (z : P) : ℂ := β z • L j (read z)
  let t (j : Fin 2) := cutColumn E a χ j
  let s' : ASDConfiguration.Section E := f 0 • t 0 + f 1 • t 1
  have hf (j : Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f j) := by
    intro z
    by_cases hz : z ∈ tsupport (β : P → ℝ)
    · exact β.contMDiffAt.smul ((L j).contMDiff.contMDiffAt.comp z (hRead z (hβ hz)))
    · have h0 : ∀ᶠ u in 𝓝 z, β u = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with u hu
        exact Function.notMem_support.mp fun hm => hu (subset_closure hm)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [h0] with u hu
      change β u = 0 at hu
      simp only [f, hu, zero_smul]
  have hterm (j : Fin 2) : ASDConfiguration.SmoothSection E (f j • t j) := by
    intro z
    exact complex_smul_section_at E (f j) (t j) z
      (hf j).contMDiffAt (hχ j).contMDiffAt
  have hs' : ASDConfiguration.SmoothSection E s' := (hterm 0).add_section (hterm 1)
  have hc (z : P) (hz : χ z = 1) (j : Fin 2) : restrictedFrame E a z (t j z) = coordinateBasis₂ j := by
    simp [t, cutColumn, hz, coordinateBasis₂]
  have hEq : ∀ᶠ z in 𝓝 q, s z = s' z := by
    filter_upwards [hPlateau, β.eventuallyEq_one] with z hz hb
    apply (restrictedFrame E a z).injective
    change read z = restrictedFrame E a z (f 0 z • t 0 z + f 1 z • t 1 z)
    rw [map_add, map_smul, map_smul, hc z hz, hc z hz]
    simpa [f, hb, L, Fin.sum_univ_two] using (basis₂_linear_read (read z)).symm
  have hConn : A.val.val s q = A.val.val s' q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hs q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))
      (hs'.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem hEq
  have hAdd : A.val.val s' q =
      A.val.val (f 0 • t 0) q + A.val.val (f 1 • t 1) q :=
    A.val.val.isCovariantDerivativeOnUniv.add
      ((hterm 0).contMDiffAt.mdifferentiableAt (by simp))
      ((hterm 1).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ q)
  have hfq (j : Fin 2) : f j q = read q j := by
    have hβq : β q = 1 := β.eventuallyEq_one.self_of_nhds
    change β q • L j (read q) = read q j
    rw [hβq, one_smul]; rfl
  have hfd (j : Fin 2) : mvfderiv (𝓡 4) (f j) q v = (mvfderiv (𝓡 4) read q v) j := by
    have he : f j =ᶠ[𝓝 q] (L j ∘ read) := by
      filter_upwards [β.eventuallyEq_one] with y hy
      simp [f, hy]
    have hd := DFunLike.congr_fun
      (KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq (𝓡 4) he) v
    rw [hd]
    exact DFunLike.congr_fun
      (constantCLM_mvfderiv (G := G) (L j) read q (hr.mdifferentiableAt (by simp))) v
  have hPlateauq : χ q = 1 := hPlateau.self_of_nhds
  have hLeib (j : Fin 2) :
      restrictedFrame E a q (A.val.val (f j • t j) q v) =
        read q j • restrictedFrame E a q (A.val.val (t j) q v) +
          (mvfderiv (𝓡 4) read q v) j • coordinateBasis₂ j := by
    change restrictedFrame E a q (A.val.val (fun z => f j z • t j z) q v) = _
    rw [A.property.1 (f j) (t j) (hf j) (hχ j) q v, map_add, map_smul, map_smul,
      hfq, hfd, hc q hPlateauq]
  rw [hConn, hAdd, _root_.add_apply, map_add, hLeib, hLeib]
  have hBasis := basis₂_linear_read (mvfderiv (𝓡 4) read q v)
  have hMatrix :
      modelAction (cutColumnMatrix E a χ A q v) (read q) =
        read q 0 • restrictedFrame E a q (A.val.val (t 0) q v) +
        read q 1 • restrictedFrame E a q (A.val.val (t 1) q v) := by
    rw [modelAction_apply]
    ext i
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
    change
      (restrictedFrame E a q (A.val.val (t 0) q v)) i * read q 0 +
        (restrictedFrame E a q (A.val.val (t 1) q v)) i * read q 1 = _
    simp only [smul_eq_mul]
    ring
  rw [Fin.sum_univ_two] at hBasis
  rw [hMatrix]
  apply Eq.trans _ (congrArg (fun a => a + _) hBasis)
  abel

private theorem cut_curvature_in_invertible_chart :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (a : ASDGeometry.Complement G) (χ : ASDGeometry.Complement G → ℝ),
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) →
    ∀ (φ : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U →
      (∀ y ∈ U, φ y ∈ complementFrameDomain E a ∧ χ =ᶠ[𝓝 (φ y)] (fun _ => 1)) →
      (∀ y ∈ U, (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ y).IsInvertible) →
      let T := coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) φ
      ∀ y ∈ U, ContDiffAt ℝ ∞ T y ∧
        ∀ (v w : Model 4) (s : E.Fiber (φ y)),
          FrameOp (matrixFormCurvature T y v w) (restrictedFrame E a (φ y) s) =
            restrictedFrame E a (φ y) (ASDAdjoint.AdjointFiber.toEnd _
              (F (φ y) ![mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ y v,
                mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ y w]) s) := by
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  intro A F hF a χ hχ φ U hU hφ hCut hInv T y hy
  let P := ASDGeometry.Complement G
  let I := 𝓘(ℝ, Model 4)
  let W := complementFrameDomain E a
  let q := φ y
  have hW : IsOpen W := complementFrameDomain_open E a
  have hAt (z : Model 4) (hz : z ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ z :=
    (hφ z hz).contMDiffAt (hU.mem_nhds hz)
  have hT : ContDiffAt ℝ ∞ T y := by
    have hPull := KnotHolonomy.Dots.Development.ReferenceConnection.manifoldPullback_contMDiffOn
      I (𝓡 4) (cutColumnMatrix E a χ A) φ
      hU hφ (t := W) (fun z hz => (hCut z hz).1)
      (originalCutColumnMatrix_smoothOn E a χ A hχ)
    rw [← contDiffWithinAt_univ]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply ContDiffAt.contDiffWithinAt
    let t : Model 4 → TangentBundle I (Model 4) := fun x => ⟨x,v⟩
    have ht : ContMDiff I I.tangent ∞ t := by
      apply contMDiff_vectorSpace_iff_contDiff.mpr
      change ContDiff ℝ ∞ (fun _ : Model 4 => v)
      exact contDiff_const
    have hMap : MapsTo t U {u : TangentBundle I (Model 4) | u.proj ∈ U} := fun _ hz => hz
    have h := hPull.comp (I'' := 𝓘(ℝ, Matrix2)) ht.contMDiffOn hMap
    exact (h.contDiffOn y hy).contDiffAt (hU.mem_nhds hy)
  refine ⟨hT, ?_⟩
  intro v w s
  let V := mfderiv I (𝓡 4) φ y
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (V v)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (V w)
  obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s
  let Γ := fun z => modelAction.comp (T z)
  let read := fun (τ : ASDConfiguration.Section E) z => restrictedFrame E a (φ z) (τ (φ z))
  let pull := _root_.VectorField.mpullback I (𝓡 4) φ
  let X' := pull X
  let Y' := pull Y
  let Z := _root_.VectorField.mlieBracket (𝓡 4) X Y
  let dX : ASDConfiguration.Section E := fun z => A.val.val σ z (X z)
  let dY : ASDConfiguration.Section E := fun z => A.val.val σ z (Y z)
  have hD (L : ASDConfiguration.VectorField (G := G)) (hL : ASDConfiguration.SmoothVectorField L) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun z => (⟨z, A.val.val σ z (L z)⟩ : TotalSpace SU2Model E.Fiber)) W := by
    have hA := originalConnection_contMDiffOn_of_global E A.val.val A.val.property W hW
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun z => (⟨z,σ z⟩ : TotalSpace SU2Model E.Fiber)) W := hσ.contMDiffOn
    have hAs := hA.contMDiff (σ := σ) (by simpa using hsOn)
    intro z hz
    exact (((hAs z hz).contMDiffAt (hW.mem_nhds hz)).clm_bundle_apply (hL z)).contMDiffWithinAt
  have hRow (z : Model 4) (hz : z ∈ U) (L : ASDConfiguration.VectorField (G := G))
      (τ : ASDConfiguration.Section E)
      (hτ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun r => (⟨r,τ r⟩ : TotalSpace SU2Model E.Fiber)) W) :
      restrictedFrame E a (φ z) (A.val.val τ (φ z) (L (φ z))) =
        coordinateConnection Γ (pull L) (read τ) z := by
    have h := local_cut_connection E A a χ τ (φ z) (hCut z hz).1 hχ (hCut z hz).2 hτ
      (L (φ z))
    have hread := restrictedFrame_forward_smoothAt E a (φ z) (hCut z hz).1 τ
      ((hτ (φ z) (hCut z hz).1).contMDiffAt (hW.mem_nhds (hCut z hz).1))
    have hd := directional_in_local_coordinates φ z ((hAt z hz).mdifferentiableAt (by simp))
      (hInv z hz) (fun r => restrictedFrame E a r (τ r)) (hread.mdifferentiableAt (by simp))
      (L (φ z))
    have hPush : mfderiv I (𝓡 4) φ z (pull L z) = L (φ z) :=
      (hInv z hz).self_apply_inverse _
    unfold coordinateConnection
    rw [show fderiv ℝ (read τ) z (pull L z) = _ from hd]
    change restrictedFrame E a (φ z) (A.val.val τ (φ z) (L (φ z))) = _ +
      modelAction (cutColumnMatrix E a χ A (φ z) (mfderiv I (𝓡 4) φ z (pull L z))) (read τ z)
    rw [hPush]
    exact h
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun z => (⟨z,σ z⟩ : TotalSpace SU2Model E.Fiber)) W := hσ.contMDiffOn
  have hXg : read dX =ᶠ[𝓝 y] coordinateConnection Γ X' (read σ) :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y, z ∈ U from hU.mem_nhds hy) (fun z hz => hRow z hz X σ hsOn)
  have hYg : read dY =ᶠ[𝓝 y] coordinateConnection Γ Y' (read σ) :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y, z ∈ U from hU.mem_nhds hy) (fun z hz => hRow z hz Y σ hsOn)
  have hZ : pull Z y = _root_.VectorField.lieBracket ℝ X' Y' y := by
    let _ : IsManifold (𝓡 4) (minSmoothness ℝ 2) P :=
      IsManifold.of_le (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    have hb := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := 𝓡 4)
      ((hX q).mdifferentiableAt (by simp)) ((hY q).mdifferentiableAt (by simp))
      (hAt y hy) (by simp)
    have he : _root_.VectorField.mlieBracket I X' Y' y = _root_.VectorField.lieBracket ℝ X' Y' y := by
      change _root_.VectorField.mlieBracketWithin 𝓘(ℝ, Model 4) X' Y' univ y = _
      rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
    exact hb.trans he
  have hpull (L : ASDConfiguration.VectorField (G := G)) (hL : ASDConfiguration.SmoothVectorField L) :
      DifferentiableAt ℝ (pull L) y := by
    have h := (hL q).mpullback_vectorField_preimage (hAt y hy) (hInv y hy) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp h).differentiableAt (by simp)
  have hRead : ContDiffAt ℝ ∞ (read σ) y := by
    exact (contMDiffAt_iff_contDiffAt).mp
      ((restrictedFrame_forward_smoothAt E a q (hCut y hy).1 σ (hσ q)).comp y (hAt y hy))
  have hΓ : DifferentiableAt ℝ Γ y :=
    (differentiableAt_const (c := modelAction)).clm_comp (hT.differentiableAt (by simp))
  have hNative :
      restrictedFrame E a q (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y σ q) =
        coordinateCurvature Γ y (X' y) (Y' y) (read σ y) := by
    unfold ASDClosedGraph.nativeCurvatureAction
    simp only [map_sub]
    rw [show restrictedFrame E a q (A.val.val dY q (X q)) = _ from hRow y hy X dY (hD Y hY),
        show restrictedFrame E a q (A.val.val dX q (Y q)) = _ from hRow y hy Y dX (hD X hX),
        hRow y hy Z σ hsOn]
    exact coordinate_cartan_of_germs Γ X' Y' (pull Z) (read σ) (read dX) (read dY)
      y hΓ (hpull X hX) (hpull Y hY) hRead hXg hYg hZ
  change X q = V v at hXq
  change Y q = V w at hYq
  change σ q = s at hσq
  have hx : X' y = v := by
    change V.inverse (X q) = v
    rw [hXq]
    exact (hInv y hy).inverse_apply_self v
  have hw : Y' y = w := by
    change V.inverse (Y q) = w
    rw [hYq]
    exact (hInv y hy).inverse_apply_self w
  have h := hF X Y σ hX hY hσ q
  rw [h, hXq, hYq, hσq, hx, hw, cartan_action T y v w (hT.differentiableAt (by simp))] at hNative
  have hσφ : σ (φ y) = s := hσq
  simpa only [read, hσφ, action_eq_frameOp] using hNative.symm

end Native

private theorem smooth_gauge_curvature_germ
    (T : Model 4 → Model 4 →L[ℝ] Matrix2) (g : Model 4 → SU2)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hT : ∀ x ∈ U, ContDiffAt ℝ ∞ T x)
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => (g y : Matrix2)) x)
    (x : Model 4) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (gaugeTransformForm T g) x ∧
      ∀ v w, matrixFormCurvature (gaugeTransformForm T g) x v w =
        (g x : Matrix2) * matrixFormCurvature T x v w * ((g x)⁻¹ : SU2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let β : ContDiffBump x := ⟨ε / 2, ε, by positivity, by linarith⟩
  let r := fun y : Model 4 => x + β y • (y - x)
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const))
  have hmap (y : Model 4) : r y ∈ U := by
    by_cases hy : dist y x < ε
    · apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖x + β y • (y - x) - x‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt (dist_eq_norm y x ▸ hy)
    · have h0 : β y = 0 := β.zero_of_le_dist (le_of_not_gt hy)
      simpa only [r, h0, zero_smul, add_zero] using hx
  have hid : r =ᶠ[𝓝 x] id := by
    filter_upwards [β.eventuallyEq_one] with y hy
    change β y = 1 at hy
    simp [r, hy, add_comm x]
  let T' := T ∘ r
  let g' := g ∘ r
  have hT' : ContDiff ℝ ∞ T' :=
    contDiff_iff_contDiffAt.mpr fun y => (hT (r y) (hmap y)).comp y hr.contDiffAt
  have hg' : ContDiff ℝ ∞ (fun y => (g' y : Matrix2)) :=
    contDiff_iff_contDiffAt.mpr fun y => (hg (r y) (hmap y)).comp y hr.contDiffAt
  have hTe : T =ᶠ[𝓝 x] T' := hid.symm.fun_comp T
  have hge : g =ᶠ[𝓝 x] g' := hid.symm.fun_comp g
  have hde : fderiv ℝ (fun z => (g z : Matrix2)) =ᶠ[𝓝 x]
      fderiv ℝ (fun z => (g' z : Matrix2)) :=
    (hge.fun_comp (fun k : SU2 => (k : Matrix2))).fderiv
  have he : gaugeTransformForm T g =ᶠ[𝓝 x] gaugeTransformForm T' g' := by
    filter_upwards [hTe, hge, hde] with y h1 h2 h3
    ext v : 1
    simp only [gaugeTransformForm_apply, h1, h2, h3]
  refine ⟨(gaugeTransformForm_contDiff T' g' hT' hg').contDiffAt.congr_of_eventuallyEq he, ?_⟩
  intro v w
  have h := matrixFormCurvature_gaugeTransform T' g' hT' hg' x v w
  unfold matrixFormCurvature at h ⊢
  rw [he.eq_of_nhds, he.fderiv_eq, h, ← hge.eq_of_nhds, ← hTe.eq_of_nhds, ← hTe.fderiv_eq]

theorem the_normalized_end_germ_has_the_same_native_cartan_curvature :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool),
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let End : Set P := Subtype.val ⁻¹' range (ASDGeometry.openEndMap (d := d) e)
    ∃ (D : P → P → Matrix2)
      (C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2),
      ∀ (p : P), p ∈ End →
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      let I := 𝓘(ℝ, Model 4)
      let c := extChartAt (𝓡 4) p
      let φ : Model 4 → P := c.symm
      let V := fun y => mfderiv I (𝓡 4) φ y
      ∃ (a : P) (χ : P → ℝ) (U : Set (Model 4)) (g : Model 4 → SU2),
        IsOpen U ∧ c p ∈ U ∧ U ⊆ c.target ∧ MapsTo φ U End ∧
        (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
        let T := coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) φ
        let B := gaugeTransformForm T g
        ∀ y ∈ U,
          (V y).IsInvertible ∧
          φ y ∈ complementFrameDomain E a ∧ χ =ᶠ[𝓝 (φ y)] (fun _ => 1) ∧
          ContDiffAt ℝ ∞ T y ∧ ContDiffAt ℝ ∞ B y ∧ (g y : Matrix2) = D a (φ y) ∧
          (∀ s, op (D a (φ y)) (restrictedFrame E a (φ y) s) =
            ASDReference.endCoefficient E e (φ y) s) ∧
          (∀ v, B y v = C A (φ y) (V y v) ∧ B y v ∈ su2) ∧
          ∀ (v w : Model 4) (s : E.Fiber (φ y)),
            matrixFormCurvature B y v w =
              D a (φ y) * matrixFormCurvature T y v w * star (D a (φ y)) ∧
            op (matrixFormCurvature B y v w) (ASDReference.endCoefficient E e (φ y) s) =
              ASDReference.endCoefficient E e (φ y)
                (ASDAdjoint.AdjointFiber.toEnd _ (F (φ y) ![V y v, V y w]) s) := by
  classical
  intro K d ν omega S e G E P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro op End
  let Uend := {p : P | ∃ r : Completion.PositiveTime,
    ∃ z : Complement (ASDGeometry.endKnot (K := K) e), p = endSlice G e r z}
  obtain ⟨D,C,hcut,hD,hC,_,_⟩ :=
    a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport S e
  have hEnd : IsOpen End := by
    have ho := (openEndEmbedding G e).isOpenMap (Set.univ : Set (UnitS3 × Completion.PositiveTime)) isOpen_univ
    rw [Set.image_univ] at ho
    exact ho.preimage continuous_subtype_val
  have hInto : End ⊆ Uend := by
    intro q hq
    obtain ⟨r,hr⟩ := hq
    have hOff : ASDGeometry.openEndMap (d := d) e r ∉ range (Completion.surfaceMap d) := by
      rw [hr]
      exact q.property
    let z : Complement (ASDGeometry.endKnot (K := K) e) := ⟨r.1,(endOffAxis_iff G e r).mp hOff⟩
    refine ⟨r.2,z,Subtype.ext ?_⟩
    change q.val = ASDGeometry.openEndMap (d := d) e (sliceParameter e r.2 z)
    simpa [sliceParameter, z] using hr.symm
  refine ⟨D,C,?_⟩
  intro p hp A F hF I c φ V
  obtain ⟨a,χ,ha,hcols,hχ⟩ := hcut p
  let W := End ∩ (complementFrameDomain E a ∩ interior {q : P | χ q = 1})
  let U := c.target ∩ φ ⁻¹' W
  have hW : IsOpen W := hEnd.inter ((complementFrameDomain_open E a).inter isOpen_interior)
  have hφon : ContMDiffOn I (𝓡 4) ∞ φ c.target := contMDiffOn_extChartAt_symm p
  have hU : IsOpen U := hφon.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target p) hW
  have hpW : p ∈ W := ⟨hp,ha,mem_interior_iff_mem_nhds.mpr hχ⟩
  have hc : c p ∈ U := ⟨mem_extChartAt_target p, by
    change φ (c p) ∈ W
    rw [show φ (c p) = p from extChartAt_to_inv p]
    exact hpW⟩
  have hφ (y : Model 4) (hy : y ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ y :=
    ((hφon.mono inter_subset_left) y hy).contMDiffAt (hU.mem_nhds hy)
  have hInv (y : Model 4) (hy : y ∈ U) : (V y).IsInvertible := by
    have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := p) hy.1
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using hi
  have hPlateau (y : Model 4) (hy : y ∈ U) :
      χ =ᶠ[𝓝 (φ y)] (fun _ => 1) := mem_interior_iff_mem_nhds.mp hy.2.2.2
  have hDAt (y : Model 4) (hy : y ∈ U) :=
    (hD (φ y) (hInto hy.2.1) a).2.2 hy.2.2.1
  let g (y : Model 4) : SU2 :=
    if hg : D a (φ y) ∈ SU2 then ⟨D a (φ y),hg⟩ else 1
  have hg (y : Model 4) (hy : y ∈ U) : (g y : Matrix2) = D a (φ y) := by
    simp only [g, dite_eq_left (hD (φ y) (hInto hy.2.1) a).1]
  have hge (y : Model 4) (hy : y ∈ U) :
      (fun z => (g z : Matrix2)) =ᶠ[𝓝 y] D a ∘ φ :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y, z ∈ U from hU.mem_nhds hy) (fun z hz => hg z hz)
  have hgs (y : Model 4) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fun z => (g z : Matrix2)) y :=
    ((contMDiffAt_iff_contDiffAt.mp ((hDAt y hy).comp y (hφ y hy)))).congr_of_eventuallyEq (hge y hy)
  have hStar (y : Model 4) (hy : y ∈ U) :
      (((g y)⁻¹ : SU2) : Matrix2) = star (D a (φ y)) := by
    change star (g y : Matrix2) = _
    rw [hg y hy]
  let T := coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) φ
  let B := gaugeTransformForm T g
  have hNative := cut_curvature_in_invertible_chart E A F hF a χ hcols φ U hU
    (hφon.mono inter_subset_left) (fun y hy => ⟨hy.2.2.1,hPlateau y hy⟩) hInv
  have hGauge := smooth_gauge_curvature_germ T g U hU (fun y hy => (hNative y hy).1) hgs
  refine ⟨a,χ,U,g,hU,hc,inter_subset_left,fun y hy => hy.2.1,hcols,?_⟩
  intro T' B' y hy
  have hRead := (hD (φ y) (hInto hy.2.1) a).2.1
  refine ⟨hInv y hy,hy.2.2.1,hPlateau y hy,(hNative y hy).1,
    (hGauge y hy).1,hg y hy,hRead,?_,?_⟩
  · intro v
    have hder : fderiv ℝ (D a ∘ φ) y v = mvfderiv (𝓡 4) (D a) (φ y) (V y v) := by
      have he := mvfderiv_comp_apply y ((hDAt y hy).mdifferentiableAt (by simp))
        ((hφ y hy).mdifferentiableAt (by simp)) v
      rw [mvfderiv_eq_fderiv] at he
      exact he
    constructor
    · change gaugeTransformForm T g y v = _
      rw [gaugeTransformForm_apply, hg y hy, hStar y hy,
        (hge y hy).fderiv_eq, hder,
        hC (φ y) (hInto hy.2.1) a χ ⟨hy.2.2.1,hcols,hPlateau y hy⟩ A]
      rw [sub_mul]
      rfl
    · exact gaugeTransformForm_mem_su2 T g y v
        (the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau E a χ A hcols
          (φ y) _ (hPlateau y hy)) ((hgs y hy).differentiableAt (by simp))
  intro v w s
  have hCov := (hGauge y hy).2 v w
  rw [hStar y hy, hg y hy] at hCov
  refine ⟨hCov,?_⟩
  let D₀ := D a (φ y)
  have hInvD : star D₀ * D₀ = 1 := by
    change star (D a (φ y)) * D a (φ y) = 1
    rw [← hStar y hy, ← hg y hy]
    change ((g y)⁻¹ * g y : SU2).val = 1
    simp
  have hCancel (z : SU2Model) : op (star D₀) (op D₀ z) = z := by
    calc
      op (star D₀) (op D₀ z) = op (star D₀ * D₀) z := by rw [map_mul]; rfl
      _ = z := by rw [hInvD, map_one]; rfl
  have hNativeRow := (hNative y hy).2 v w s
  rw [hCov, ← hRead s, map_mul, map_mul]
  change op D₀ (op (matrixFormCurvature T y v w)
    (op (star D₀) (op D₀ (restrictedFrame E a (φ y) s)))) = _
  rw [hCancel, hNativeRow]
  exact hRead _

#print axioms the_normalized_end_germ_has_the_same_native_cartan_curvature

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature
