import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar

noncomputable section

open Set Filter Function Manifold Bundle Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
open B2853NativeDeterminantFrame
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice sliceParameter from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnclockedAtomHasItsActualEndFrameCoefficient

universe u

theorem the_unclocked_actual_tube_has_one_smooth_end_frame_coefficient_with_its_true_spatial_read :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity)
      (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S A.val.val),
    let X := ℝ × (ℝ × ℂ)
    let I := 𝓘(ℝ, X)
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let O : Set X := {x | 1 < x.2.1 ∧ ‖x.2.2‖ < 1}
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ (D : NativeP S → NativeP S → Matrix2) (B : X → X →L[ℝ] Matrix2),
      IsOpen O ∧ ContDiffOn ℝ ∞ B O ∧
      (∀ x ∈ O, ∀ v, B x v ∈ su2) ∧
      (∀ x ∈ O, ∀ a, D a (Q x) ∈ SU2 ∧
        ∀ w, op (D a (Q x)) (restrictedFrame S.bundle a (Q x) w) =
          ASDReference.endCoefficient S.bundle e (Q x) w) ∧
      (∀ x ∈ O, ∀ a χ, Q x ∈ complementFrameDomain S.bundle a →
        (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle a χ j)) →
        χ =ᶠ[𝓝 (Q x)] (fun _ => 1) → ∀ v,
          B x v = (D a (Q x) * cutColumnMatrix S.bundle a χ A (Q x) (mfderiv I (𝓡 4) Q x v) -
            fderiv ℝ (D a ∘ Q) x v) * star (D a (Q x))) ∧
      ∀ (r : Completion.PositiveTime) (hr : 1 < r.val) (t : ℝ) (z : ℂ), ‖z‖ < 1 →
        let β := fun s : ℝ => G.tori.q i (s,z)
        B (t,(r.val,z)) (1,(0,0)) =
          (R.connection e r hr).val (β t) (realCurveTangent (𝓡 3) β t) := by
  classical
  intro K d ν omega S hS hν
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i A R X I Q O op
  let E := S.bundle
  let U := {p : NativeP S | ∃ r : Completion.PositiveTime, ∃ z : EndBase K e,
    p = endSlice S.completion e r z}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const)
  have hAt (x : X) (hx : x ∈ O) : ContMDiffAt I (𝓡 4) ∞ Q x :=
    (the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound S hS hν e c hc G i).1
      x hx.1 hx.2.le
  have hSlice (r : Completion.PositiveTime) (hr : 1 < r.val) (s : ℝ) (z : ℂ) :
      Q (s,(r.val,z)) = endSlice S.completion e r (G.tori.q i (s,z)) := by
    apply Subtype.ext
    rw [show (Q (s,(r.val,z))).val =
      canonicalEndPoint (disk := d) e (endTimeCylinder K e (r.val,G.tori.q i (s,z)))
      from hc.1 _]
    simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left hr, endSlice, sliceParameter,
      ASDGeometry.endPoint]
  have hU (x : X) (hx : x ∈ O) : Q x ∈ U := by
    let r : Completion.PositiveTime := ⟨x.2.1, zero_lt_one.trans hx.1⟩
    exact ⟨r, G.tori.q i (x.1,x.2.2), hSlice r hx.1 x.1 x.2.2⟩
  obtain ⟨D,C,hCut,hD,hC,_,hPath⟩ :=
    a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport
      S e
  choose b χb hb using hCut
  let cutGood := fun (a : NativeP S) (χ : NativeP S → ℝ) (p : NativeP S) =>
    p ∈ complementFrameDomain E a ∧
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
    χ =ᶠ[𝓝 p] (fun _ => 1)
  let g (a : NativeP S) (x : X) : SU2 :=
    if he : D a (Q x) ∈ SU2 then ⟨D a (Q x),he⟩ else 1
  let T (a : NativeP S) (χ : NativeP S → ℝ) : X → X →L[ℝ] Matrix2 :=
    coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) Q
  let B (x : X) : X →L[ℝ] Matrix2 :=
    gaugeTransformForm (T (b (Q x)) (χb (Q x))) (g (b (Q x))) x
  have hg (a : NativeP S) (x : X) (hx : x ∈ O) : (g a x : Matrix2) = D a (Q x) := by
    simp only [g, dite_eq_left (hD (Q x) (hU x hx) a).1]
  have hInv (a : NativeP S) (x : X) (hx : x ∈ O) :
      (((g a x)⁻¹ : SU2) : Matrix2) = star (D a (Q x)) := by
    change star (g a x : Matrix2) = _
    rw [hg a x hx]
  have hDAt (x : X) (hx : x ∈ O) (a : NativeP S)
      (ha : Q x ∈ complementFrameDomain E a) :
      ContDiffAt ℝ ∞ (D a ∘ Q) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((hD (Q x) (hU x hx) a).2.2 ha).comp x (hAt x hx))
  have hge (x : X) (hx : x ∈ O) (a : NativeP S) :
      (fun y => (g a y : Matrix2)) =ᶠ[𝓝 x] D a ∘ Q :=
    (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono (fun y hy => hg a y hy)
  have hFormula (x : X) (hx : x ∈ O) (a : NativeP S) (χ : NativeP S → ℝ)
      (ha : cutGood a χ (Q x)) (v : X) :
      gaugeTransformForm (T a χ) (g a) x v = C A (Q x) (mfderiv I (𝓡 4) Q x v) := by
    have hDer : fderiv ℝ (D a ∘ Q) x v =
        mvfderiv (𝓡 4) (D a) (Q x) (mfderiv I (𝓡 4) Q x v) := by
      have h := mvfderiv_comp_apply x
        (((hD (Q x) (hU x hx) a).2.2 ha.1).mdifferentiableAt (by simp))
        ((hAt x hx).mdifferentiableAt (by simp)) v
      rw [mvfderiv_eq_fderiv] at h
      exact h
    rw [gaugeTransformForm_apply, hg a x hx, hInv a x hx, (hge x hx a).fderiv_eq,
      hDer, hC (Q x) (hU x hx) a χ ha A]
    exact (sub_mul _ _ _).symm
  have hB (x : X) (hx : x ∈ O) (a : NativeP S) (χ : NativeP S → ℝ)
      (ha : cutGood a χ (Q x)) : B x = gaugeTransformForm (T a χ) (g a) x := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hFormula x hx (b (Q x)) (χb (Q x)) (hb (Q x)) v).trans
      (hFormula x hx a χ ha v).symm
  have hTA (x : X) (hx : x ∈ O) (a : NativeP S) (χ : NativeP S → ℝ)
      (ha : cutGood a χ (Q x)) : ContDiffAt ℝ ∞ (T a χ) x := by
    let W := O ∩ Q ⁻¹' complementFrameDomain E a
    have hQO : ContMDiffOn I (𝓡 4) ∞ Q O := fun y hy => (hAt y hy).contMDiffWithinAt
    have hW : IsOpen W := hQO.continuousOn.isOpen_inter_preimage hO (complementFrameDomain_open E a)
    have hxW : x ∈ W := ⟨hx,ha.1⟩
    have hpull := manifoldPullback_contMDiffOn I (𝓡 4) (cutColumnMatrix E a χ A) Q
      hW (hQO.mono inter_subset_left) (t := complementFrameDomain E a)
      (fun _ hy => hy.2) (originalCutColumnMatrix_smoothOn E a χ A ha.2.1)
    rw [← contDiffWithinAt_univ]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply ContDiffAt.contDiffWithinAt
    let w : X → TangentBundle I X := fun y => ⟨y,v⟩
    have hw : ContMDiff I I.tangent ∞ w := by
      apply contMDiff_vectorSpace_iff_contDiff.mpr
      change ContDiff ℝ ∞ (fun _ : X => v)
      exact contDiff_const
    have hMap : MapsTo w W {u : TangentBundle I X | u.proj ∈ W} := fun _ hy => hy
    have hComp := hpull.comp (I'' := 𝓘(ℝ, Matrix2)) hw.contMDiffOn hMap
    exact (hComp.contDiffOn x hxW).contDiffAt (hW.mem_nhds hxW)
  have hsmooth : ContDiffOn ℝ ∞ B O := by
    intro x hx
    let a := b (Q x)
    let χ := χb (Q x)
    have ha : cutGood a χ (Q x) := hb (Q x)
    have hGood : ∀ᶠ y in 𝓝 x, y ∈ O ∧ cutGood a χ (Q y) := by
      have hχ : Q x ∈ interior {p : NativeP S | χ p = 1} :=
        mem_interior_iff_mem_nhds.mpr ha.2.2
      have hN := ((complementFrameDomain_open E a).inter isOpen_interior).mem_nhds
        (show Q x ∈ complementFrameDomain E a ∩ interior {p : NativeP S | χ p = 1}
          from ⟨ha.1,hχ⟩)
      filter_upwards [hO.mem_nhds hx, (hAt x hx).continuousAt.eventually_mem hN] with y hy hya
      exact ⟨hy,hya.1,ha.2.1,mem_interior_iff_mem_nhds.mp hya.2⟩
    have he : B =ᶠ[𝓝 x] gaugeTransformForm (T a χ) (g a) :=
      hGood.mono (fun y hy => hB y hy.1 a χ hy.2)
    have hgA := (hDAt x hx a ha.1).congr_of_eventuallyEq (hge x hx a)
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.congr_of_eventuallyEq _ he
    rw [← contDiffWithinAt_univ]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply ContDiffAt.contDiffWithinAt
    have hcA := (hTA x hx a χ ha).clm_apply (contDiffAt_const (c := v))
    have hi : ContDiffAt ℝ ∞ (fun y => (((g a y)⁻¹ : SU2) : Matrix2)) x :=
      matrix_conjTranspose_contDiff.contDiffAt.comp x hgA
    have mulAt {f k : X → Matrix2}
        (hf : ContDiffAt ℝ ∞ f x) (hk : ContDiffAt ℝ ∞ k x) :
        ContDiffAt ℝ ∞ (fun y => f y * k y) x :=
      (matrix_contDiff_mul_coordinates (E := Matrix2 × Matrix2) contDiff_fst
        contDiff_snd).contDiffAt.comp x (hf.prodMk hk)
    have hd := (hgA.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
    simp only [gaugeTransformForm_apply]
    exact (mulAt (mulAt hgA hcA) hi).sub (mulAt hd hi)
  refine ⟨D,B,hO,hsmooth,?_,?_,?_,?_⟩
  · intro x hx v
    let a := b (Q x)
    let χ := χb (Q x)
    have ha : cutGood a χ (Q x) := hb (Q x)
    rw [hB x hx a χ ha]
    apply gaugeTransformForm_mem_su2
    · exact the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau E a χ A ha.2.1
        (Q x) _ ha.2.2
    · exact ((hDAt x hx a ha.1).congr_of_eventuallyEq (hge x hx a)).differentiableAt (by simp)
  · intro x hx a
    exact ⟨(hD (Q x) (hU x hx) a).1, (hD (Q x) (hU x hx) a).2.1⟩
  · intro x hx a χ ha hχ hPlateau v
    have h := hFormula x hx (b (Q x)) (χb (Q x)) (hb (Q x)) v
    have hDer : fderiv ℝ (D a ∘ Q) x v =
        mvfderiv (𝓡 4) (D a) (Q x) (mfderiv I (𝓡 4) Q x v) := by
      have he := mvfderiv_comp_apply x
        (((hD (Q x) (hU x hx) a).2.2 ha).mdifferentiableAt (by simp))
        ((hAt x hx).mdifferentiableAt (by simp)) v
      rw [mvfderiv_eq_fderiv] at he
      exact he
    exact h.trans (by rw [hC (Q x) (hU x hx) a χ ⟨ha,hχ,hPlateau⟩ A, hDer])
  · intro r hr t z hz β
    let x : X := (t,(r.val,z))
    let v : X := (1,(0,0))
    let line : ℝ → X := fun s => (s,(r.val,z))
    have hx : x ∈ O := ⟨hr,hz⟩
    have hβ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ β := by
      intro s
      have hl : ContDiff ℝ ∞ (fun p : ℝ => (p,z)) := contDiff_id.prodMk contDiff_const
      exact (G.tori.smooth_at i s z hz.le).comp s hl.contMDiff.contMDiffAt
    let γ := endSlice S.completion e r ∘ β
    have hγ : Q ∘ line = γ := funext (fun s => hSlice r hr s z)
    have hline : HasDerivAt line v t := (hasDerivAt_id t).prodMk (hasDerivAt_const t (r.val,z))
    have hDline : mfderiv 𝓘(ℝ,ℝ) I line t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (line t)).symm v := by
      rw [mfderiv_eq_fderiv]
      change deriv line t = v
      exact hline.deriv
    have hv : realCurveTangent (𝓡 4) γ t = mfderiv I (𝓡 4) Q x v := by
      unfold realCurveTangent
      rw [← hγ, mfderiv_comp_apply t ((hAt x hx).mdifferentiableAt (by simp))
        hline.differentiableAt.mdifferentiableAt]
      rw [hDline]
      rfl
    obtain ⟨_, hAll⟩ := hPath r β hβ
    obtain ⟨_, _, _, _, _, hVR⟩ := hAll A
    have he := ((hVR hr R).1 t)
    change C A (γ t) (realCurveTangent (𝓡 4) γ t) = _ at he
    have hpoints : γ t = Q x := (congrFun hγ t).symm
    -- The preceding velocity identity is already at the same underlying tangent type.
    rw [hv] at he
    change B x v = _
    have hSame :
        C A (Q x) (mfderiv I (𝓡 4) Q x v) = C A (γ t) (mfderiv I (𝓡 4) Q x v) :=
      congrArg (fun p : NativeP S => C A p (mfderiv I (𝓡 4) Q x v)) hpoints.symm
    exact (hFormula x hx (b (Q x)) (χb (Q x)) (hb (Q x)) v).trans (hSame.trans he)

#print axioms the_unclocked_actual_tube_has_one_smooth_end_frame_coefficient_with_its_true_spatial_read

end KnotHolonomy.ProofExecution20261113.OriginalUnclockedAtomHasItsActualEndFrameCoefficient
