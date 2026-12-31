import KnotHolonomy.ProofExecution20261113.OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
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
open OriginalUnclockedAtomHasItsActualEndFrameCoefficient
open OriginalNormalizedEndGermReadsItsNativeCartanCurvature
open B2853NativeDeterminantFrame
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice sliceParameter from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open private endOffAxis_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

open KnotHolonomy.ProofExecution20261113.OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
open KnotHolonomy.ProofExecution20261113.OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion

namespace KnotHolonomy.ProofExecution20261113.OriginalFullNativeEndHolonomyTraceHasItsOrdinaryCurvatureDerivative

universe u

private theorem model_trace_bound (M : Matrix2) :
    ‖realMatrixTraceCLM M‖ ≤ 2 * ‖M‖ := by
  rw [realMatrixTraceCLM_apply, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖∑ i : Fin 2, M i i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hh (i : Fin 2) : ‖M i i‖ ≤ ‖M‖ :=
    (norm_le_pi_norm (M i) i).trans (norm_le_pi_norm M i)
  exact (Finset.sum_le_sum fun i _ => hh i).trans_eq (by simp)

private theorem real_trace_commutator (C M : Matrix2) :
    realMatrixTraceCLM (C * M - M * C) = 0 := by
  rw [map_sub]
  simp only [realMatrixTraceCLM_apply, Matrix.trace_mul_comm C M, sub_self]

theorem the_full_original_end_loop_has_one_periodic_coefficient_and_ordinary_trace_curvature_derivative :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity)
      (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S A.val.val) (F : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F →
    let Y₀ := ℝ × ℂ
    let X := ℝ × Y₀
    let I := 𝓘(ℝ, X)
    let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
    let O : Set X := Set.univ ×ˢ V
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
      if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
    let native : Y₀ → Matrix2 := fun y =>
      if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
    let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
    ∃ (D : NativeP S → NativeP S → Matrix2) (B : X → X →L[ℝ] Matrix2)
      (U : Y₀ → ℝ → Matrix2),
      ContDiffOn ℝ ∞ B O ∧
      (∀ x ∈ O, ∀ v, B x v ∈ su2) ∧
      (∀ x ∈ O, ∀ a, D a (Q x) ∈ SU2 ∧
        ∀ w, op (D a (Q x)) (restrictedFrame S.bundle a (Q x) w) =
          ASDReference.endCoefficient S.bundle e (Q x) w) ∧
      (∀ x ∈ O, ∀ a χ, Q x ∈ complementFrameDomain S.bundle a →
        (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle a χ j)) →
        χ =ᶠ[𝓝 (Q x)] (fun _ => 1) → ∀ v,
          B x v = (D a (Q x) * cutColumnMatrix S.bundle a χ A (Q x) (mfderiv I (𝓡 4) Q x v) -
            fderiv ℝ (D a ∘ Q) x v) * star (D a (Q x))) ∧
      (∀ y ∈ V, ∀ (t : ℝ) (w : X), B (t+1,y) w = B (t,y) w) ∧
      (∀ x ∈ O, ∀ (v w : X) (s : S.bundle.Fiber (Q x)),
        op (matrixFormCurvature B x v w) (ASDReference.endCoefficient S.bundle e (Q x) s) =
          ASDReference.endCoefficient S.bundle e (Q x)
            (ASDAdjoint.AdjointFiber.toEnd _
              (F (Q x) ![mfderiv I (𝓡 4) Q x v,mfderiv I (𝓡 4) Q x w]) s)) ∧
      (∀ y ∈ V, U y 0 = 1 ∧ U y 1 = native y ∧ ∀ s ∈ Icc (0:ℝ) 1,
        let β := G.tori.curve i y.2
        U y s ∈ SU2 ∧ HasDerivWithinAt (U y)
          (-((R₀ y).val (β s) (realCurveTangent (𝓡 3) β s) * U y s)) (Icc (0:ℝ) 1) s) ∧
      ∀ y ∈ V, ∀ v : Y₀,
        let k := fun s : ℝ => matrixFormCurvature B (s,y) (1,0) (0,v)
        let C := B (0,y) (0,v)
        let corrected := fderiv ℝ native y v + B (1,y) (0,v) * native y -
          native y * C
        let insertion := native y * (∫ s in (0:ℝ)..1, (U y s)ᴴ * k s * U y s)
        DifferentiableAt ℝ native y ∧
          corrected - fderiv ℝ native y v = C * native y - native y * C ∧
          corrected = insertion ∧
          HasFDerivAt traceRead (realMatrixTraceCLM.comp (fderiv ℝ native y)) y ∧
          fderiv ℝ traceRead y v = (Matrix.trace insertion).re ∧
          ‖fderiv ℝ traceRead y v‖ ≤ 16 * (∫ s in (0:ℝ)..1, ‖k s‖) := by
  classical
  intro K d ν omega S hS hν
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i A R F hF Y₀ X I V O Q op R₀ native traceRead
  obtain ⟨D,B,_,hB₀,hLie₀,hFrame₀,hFormula₀,hSpace,hCartan₀⟩ :=
    the_same_actual_unclocked_end_tube_reads_its_geometric_cartan_curvature
      S hS hν e c hc G i A R F hF
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hO : IsOpen O := isOpen_univ.prod hV
  have hDom : O = {x : X | 1 < x.2.1 ∧ ‖x.2.2‖ < 1} := by
    apply Set.ext
    intro x
    change (x.1 ∈ (Set.univ : Set ℝ) ∧ x.2 ∈ V) ↔ (1 < x.2.1 ∧ ‖x.2.2‖ < 1)
    exact ⟨And.right, fun hx => ⟨mem_univ _,hx⟩⟩
  rw [← hDom] at hB₀ hLie₀ hFrame₀ hFormula₀ hCartan₀
  have hQ (x : X) (hx : x ∈ O) : ContMDiffAt I (𝓡 4) ∞ Q x :=
    (the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound
      S hS hν e c hc G i).1 x hx.2.1 hx.2.2.le
  let End : Set (NativeP S) := Subtype.val ⁻¹' range (ASDGeometry.openEndMap (d := d) e)
  have hQEnd (x : X) (hx : x ∈ O) : Q x ∈ End := by
    let r : Completion.PositiveTime := ⟨x.2.1,zero_lt_one.trans hx.2.1⟩
    let z := G.tori.q i (x.1,x.2.2)
    refine ⟨sliceParameter e r z,?_⟩
    symm
    rw [show (Q x).val =
      canonicalEndPoint (disk := d) e (endTimeCylinder K e (x.2.1,z)) from hc.1 _]
    simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left hx.2.1, sliceParameter]
    rfl
  obtain ⟨_,_,hChart⟩ :=
    the_normalized_end_germ_has_the_same_native_cartan_curvature S e
  let j : X := (1,0)
  let τ : X → X := fun x => x+j
  have hτ (x : X) : τ x = (x.1+1,x.2) := by
    change (x.1+1,x.2+0) = (x.1+1,x.2)
    rw [add_zero]
  have hτO (x : X) (hx : x ∈ O) : τ x ∈ O := by
    rw [hτ]
    exact ⟨mem_univ _,hx.2⟩
  have hQper (x : X) (hx : x ∈ O) : Q (τ x) = Q x := by
    rw [hτ]
    change (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1+1,x.2.2)))).val =
      (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    rw [G.tori.periodic i x.1 x.2.2 hx.2.2.le]
  have hBper (x : X) (hx : x ∈ O) (v : X) : B (τ x) v = B x v := by
    have hmeet : Q ∘ τ =ᶠ[𝓝 x] Q := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hQper y hy
    have hτder : HasFDerivAt τ (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).add_const j
    have hτmf : mfderiv I I τ x = ContinuousLinearMap.id ℝ X :=
      hτder.hasMFDerivAt.mfderiv
    have hcast (z : TangentSpace (𝓡 4) (Q x)) :
        tangentSpaceCast (𝓡 4) (Q x) ((Q ∘ τ) x) z = z := by
      rw [show (Q ∘ τ) x = Q x from hQper x hx]
      rfl
    have hTan : mfderiv I (𝓡 4) Q (τ x) v = mfderiv I (𝓡 4) Q x v := by
      calc
        _ = mfderiv I (𝓡 4) (Q ∘ τ) x v := by
          rw [mfderiv_comp_apply x ((hQ (τ x) (hτO x hx)).mdifferentiableAt (by simp))
            hτder.hasMFDerivAt.mdifferentiableAt, hτmf]
          rfl
        _ = _ := by
          rw [hmeet.mfderiv_eq]
          exact hcast _
    obtain ⟨a,χ,_,_,_,hAt,_,_,hcols,hrows⟩ :=
      hChart (Q x) (hQEnd x hx) A F hF
    let Cx := extChartAt (𝓡 4) (Q x)
    have hp : Cx.symm (Cx (Q x)) = Q x := Cx.left_inv (mem_extChartAt_source (Q x))
    have hrow := hrows (Cx (Q x)) hAt
    have hA : Q x ∈ complementFrameDomain S.bundle a := by
      have h := hrow.2.1
      change Cx.symm (Cx (Q x)) ∈ complementFrameDomain S.bundle a at h
      rwa [hp] at h
    have hχ : χ =ᶠ[𝓝 (Q x)] (fun _ => 1) := by
      have h := hrow.2.2.1
      change χ =ᶠ[𝓝 (Cx.symm (Cx (Q x)))] (fun _ => 1) at h
      rwa [hp] at h
    have hFrameGerm : (D a ∘ Q) ∘ τ =ᶠ[𝓝 x] D a ∘ Q :=
      hmeet.mono (fun _ h => congrArg (D a) h)
    have hFrameDer : fderiv ℝ (D a ∘ Q) (τ x) v = fderiv ℝ (D a ∘ Q) x v := by
      have hShift : fderiv ℝ ((D a ∘ Q) ∘ τ) x = fderiv ℝ (D a ∘ Q) (τ x) :=
        fderiv_comp_add_right j
      rw [← hShift, hFrameGerm.fderiv_eq]
    have hA' : Q (τ x) ∈ complementFrameDomain S.bundle a := by rwa [hQper x hx]
    have hχ' : χ =ᶠ[𝓝 (Q (τ x))] (fun _ => 1) := by rwa [hQper x hx]
    -- Compare the common physical-point arguments after expressing both velocities
    -- in the fixed ambient model. This avoids rewriting a dependent fiber expression.
    let v₁ : Model 4 := mfderiv I (𝓡 4) Q (τ x) v
    let v₀ : Model 4 := mfderiv I (𝓡 4) Q x v
    have hVV : v₁ = v₀ := hTan
    let readAt := fun (p : NativeP S) (w : Model 4) (dM : Matrix2) =>
      (D a p * cutColumnMatrix S.bundle a χ A p w - dM) * star (D a p)
    have hOne : B (τ x) v =
        readAt (Q (τ x)) v₁ (fderiv ℝ (D a ∘ Q) (τ x) v) :=
      hFormula₀ (τ x) (hτO x hx) a χ hA' hcols hχ' v
    have hZero : B x v = readAt (Q x) v₀ (fderiv ℝ (D a ∘ Q) x v) :=
      hFormula₀ x hx a χ hA hcols hχ v
    calc
      _ = readAt (Q (τ x)) v₁ (fderiv ℝ (D a ∘ Q) (τ x) v) := hOne
      _ = readAt (Q x) v₀ (fderiv ℝ (D a ∘ Q) x v) := by
        rw [hQper x hx,hVV,hFrameDer]
      _ = _ := hZero.symm
  have hPeriod (y : Y₀) (hy : y ∈ V) (t : ℝ) (v : X) : B (t+1,y) v = B (t,y) v := by
    simpa only [hτ] using hBper (t,y) ⟨mem_univ _,hy⟩ v
  have hSpaceRead (y : Y₀) (hy : y ∈ V) (s : ℝ) :
      B (s,y) (1,0) = (R₀ y).val (G.tori.curve i y.2 s)
        (realCurveTangent (𝓡 3) (G.tori.curve i y.2) s) := by
    dsimp only [R₀]
    rw [dite_eq_left hy.1]
    exact hSpace ⟨y.1,zero_lt_one.trans hy.1⟩ hy.1 s y.2 hy.2
  obtain ⟨β,hβ,hβread,hCov⟩ :=
    the_same_tube_endpoint_has_its_actual_covariant_curvature_integral V hV B hB₀ hLie₀
  let Y := fun y => (nonflatMatrixHolonomy (β y) (hβ y) : Matrix2)
  let U := fun y => nonflatMatrixTransport (β y) (hβ y)
  have hTime (y : Y₀) (hy : y ∈ V) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend (β y) s = (R₀ y).val (G.tori.curve i y.2 s)
        (realCurveTangent (𝓡 3) (G.tori.curve i y.2) s) := by
    let s₀ : Set.Icc (0:ℝ) 1 := ⟨s,hs⟩
    change KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend (β y) (s₀ : ℝ) = _
    rw [KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend_coe, hβread y s₀ hy]
    exact hSpaceRead y hy s
  have hNative (y : Y₀) (hy : y ∈ V) : Y y = native y := by
    let γ := G.tori.curve i y.2
    let C := R₀ y
    let γs := G.tori.curve_smooth i y.2 hy.2.le
    let path := curveCoefficientPath (𝓡 3) C.val C.2.2 γ γs
    have hpathSu : ∀ s, path s ∈ su2 :=
      fun s => C.2.1 (γ s) (realCurveTangent (𝓡 3) γ s)
    let Z := nonflatMatrixTransport path hpathSu
    have hUniq : Z 1 = Y y := by
      apply nonflatMatrixTransport_unique (β y) (hβ y) Z
        (nonflatMatrixTransport_initial _ _) _ (by norm_num)
      intro s hs
      let s₀ : Set.Icc (0:ℝ) 1 := ⟨s,hs⟩
      have hTime' : KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend path s = KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend (β y) s := by
        rw [hTime y hy s hs]
        change KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend path (s₀ : ℝ) = _
        rw [KnotHolonomy.Dots.Development.FlatCorrespondence.matrixTimeExtend_coe]
        rfl
      rw [← hTime']
      exact nonflatMatrixTransport_hasDerivWithinAt _ _ hs
    dsimp only [native]
    rw [dite_eq_left hy.2.le]
    exact hUniq.symm
  refine ⟨D,B,U,hB₀,hLie₀,hFrame₀,hFormula₀,hPeriod,hCartan₀,?_,?_⟩
  · intro y hy
    refine ⟨nonflatMatrixTransport_initial _ _,hNative y hy,?_⟩
    intro s hs
    refine ⟨nonflatMatrixTransport_mem_SU2 _ _ hs,?_⟩
    rw [← hTime y hy s hs]
    exact nonflatMatrixTransport_hasDerivWithinAt _ _ hs
  intro y hy v k C corrected insertion
  have hGerm : Y =ᶠ[𝓝 y] native := by
    filter_upwards [hV.mem_nhds hy] with q hq
    exact hNative q hq
  have hdEq : fderiv ℝ Y y = fderiv ℝ native y := hGerm.fderiv_eq
  have hAt := hCov y hy v
  have hDiff : DifferentiableAt ℝ native y := hAt.1.congr_of_eventuallyEq hGerm.symm
  have hClosed : B (1,y) (0,v) = C := by
    simpa only [zero_add] using hPeriod y hy 0 (0,v)
  have hCorrected : corrected = insertion ∧ ‖corrected‖ ≤ 8 * (∫ s in (0:ℝ)..1, ‖k s‖) := by
    simpa only [corrected, insertion, k, C, ← hdEq, ← hNative y hy] using hAt.2
  have hComm : corrected - fderiv ℝ native y v = C * native y - native y * C := by
    dsimp only [corrected]
    rw [hClosed]
    abel
  have hTrace : HasFDerivAt traceRead
      (realMatrixTraceCLM.comp (fderiv ℝ native y)) y :=
    realMatrixTraceCLM.hasFDerivAt.comp y hDiff.hasFDerivAt
  have hRead : fderiv ℝ traceRead y v =
      realMatrixTraceCLM (fderiv ℝ native y v) := by
    rw [hTrace.fderiv]
    rfl
  have hCancel : realMatrixTraceCLM corrected = fderiv ℝ traceRead y v := by
    have h0 := congrArg realMatrixTraceCLM hComm
    rw [map_sub, real_trace_commutator, sub_eq_zero] at h0
    exact h0.trans hRead.symm
  refine ⟨hDiff,hComm,hCorrected.1,hTrace,?_,?_⟩
  · rw [← hCancel, hCorrected.1, realMatrixTraceCLM_apply]
  · rw [← hCancel]
    calc
      _ ≤ 2 * ‖corrected‖ := model_trace_bound corrected
      _ ≤ _ := by nlinarith only [hCorrected.2]

end KnotHolonomy.ProofExecution20261113.OriginalFullNativeEndHolonomyTraceHasItsOrdinaryCurvatureDerivative
