import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

noncomputable section
open Set Function Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoverJetIsItsActualCovariantPullback
universe u

def ExpectedWholeB2305 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  let E := Model 4;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let Γ := originalCoverChristoffelLinear gc;
    ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
      let tensor := fun q => (β q).toContinuousMultilinearMap;
      CovariantSobolev.SmoothTensor ℝ tensor →
      ContDiffOn ℝ ∞ lift U →
      (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
      let row := fun (x u v w : E) =>
        fderiv ℝ (fun y => lift y ![v,w]) x u -
          lift x ![Γ x u v,w] - lift x ![v,Γ x u w];
      (∀ u v w : E, ContDiffOn ℝ ∞ (fun x => row x u v w) U) ∧
      (∀ (z : D) (u v w : E),
        CovariantSobolev.jetAt ℝ g Dref tensor 1 (φ z) ![j z u, j z v, j z w] =
          row z.val u v w) ∧
      ∀ (Q : Set E), IsCompact Q → Q ⊆ U →
        (∀ x ∈ U, x ∉ Q → lift x = 0) →
        ∀ x ∈ U, x ∉ Q → ∀ u v w : E, row x u v w = 0

set_option linter.style.haveILetI false

open CovariantSobolev FirstCovariantTensor

open private constant_cover_field_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

open private scalar_tensor_evaluation_in_chart from
  KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

private theorem pair_arguments_map {A B : Type*} (f : A → B) (v w : A) :
    (fun i : Fin 2 => f (![v,w] i)) = ![f v,f w] := by
  funext i
  fin_cases i <;> rfl

private theorem scalar_cover_pair_evaluation_smooth
    {U : Set (Model 4)} {lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)}
    (hLift : ContDiffOn ℝ ∞ lift U) {v w : Model 4 → Model 4}
    (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun x => lift x ![v x,w x]) U := by
  let A := Model 4
  let L : (A [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => A) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let C : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => A) ℝ →L[ℝ]
      (A →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => A) ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => A) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => A) ℝ →L[ℝ] (A →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ A ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hLeft := ((C.comp L).contDiff.comp_contDiffOn hLift).clm_apply hv
  have hAll := (D.contDiff.comp_contDiffOn hLeft).clm_apply hw
  apply hAll.congr
  intro x _
  symm
  change (continuousMultilinearCurryFin1 ℝ A ℝ
    ((lift x).toContinuousMultilinearMap.curryLeft (v x))) (w x) = _
  have hargs : Fin.cons (v x) (Fin.snoc (0 : Fin 0 → A) (w x)) = ![v x,w x] := by
    funext i
    fin_cases i <;> rfl
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply, hargs]
  rfl

/-- The scalar first jet in the original full-axis chart is the covariant
pullback of the same smooth physical two-form. -/
theorem the_same_original_scalar_axis_cover_jet_is_its_actual_covariant_pullback :
    ExpectedWholeB2305.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g E F Dref hG s C U D φ j gc Γ β lift tensor hTensor hLift hRead row
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hΓ (u v : E) : ContDiff ℝ ∞ (fun x => Γ x u v) := by
    change ContDiff ℝ ∞ (fun x => originalCoverChristoffelLinear gc x u v)
    simpa only [original_cover_christoffel_linear_value] using original_cover_christoffel_smooth gc u v
  refine ⟨?_, ?_, ?_⟩
  · intro u v w
    have hScalar : ContDiffOn ℝ ∞ (fun y => lift y ![v,w]) U :=
      scalar_cover_pair_evaluation_smooth hLift contDiffOn_const contDiffOn_const
    have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => lift y ![v,w]) x u) U :=
      (hScalar.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    exact (hd.sub (scalar_cover_pair_evaluation_smooth hLift (hΓ u v).contDiffOn contDiffOn_const)).sub
      (scalar_cover_pair_evaluation_smooth hLift contDiffOn_const (hΓ u w).contDiffOn)
  · intro z u v w
    let q := φ z
    have hMetric (y : D) (a b : E) : g.tensor (φ y) (j y a) (j y b) =
        gc.tensor y.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.val).symm a)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.val).symm b) :=
      actual_raw_original_metric_is_same_bundled_cover_pullback S hG s y a b
    obtain ⟨e, L, hL, hz, hLO, hSource, hPoint, he, hei, hPullMetric⟩ :=
      original_complement_cover_local_metric_data G (Nat.ne_of_gt hG.metric.1) C g gc hMetric z
    have hPoint' (y : E) (hy : y ∈ L) : e y = φ ⟨y,hLO hy⟩ := hPoint ⟨y,hLO hy⟩ hy
    have hEqPoint : e z.val = q := hPoint z hz
    have hInjective := same_original_normal_cover_tangent_injective G ν S.metricData hG.metric s
    rw [← hG.atlasReduction.1 s] at hInjective
    obtain ⟨X, hX, hXg⟩ := constant_cover_field_germ G (Nat.ne_of_gt hG.metric.1)
      C e L hL hLO hSource hPoint he z hz u
    obtain ⟨V, hV, hVg⟩ := constant_cover_field_germ G (Nat.ne_of_gt hG.metric.1)
      C e L hL hLO hSource hPoint he z hz v
    obtain ⟨W, hW, hWg⟩ := constant_cover_field_germ G (Nat.ne_of_gt hG.metric.1)
      C e L hL hLO hSource hPoint he z hz w
    let VF := VectorField (n := 4) (M := P)
    let pull (Y : VF) (y : E) : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y y)
    have hPull (Y : VF) (a : E)
        (hYg : ∀ᶠ y in 𝓝 z.val, ∃ hy : y ∈ D, Y (φ ⟨y,hy⟩) = j ⟨y,hy⟩ a) :
        pull Y =ᶠ[𝓝 z.val] fun _ => a := by
      filter_upwards [hYg, hL.mem_nhds hz] with y hy hyL
      obtain ⟨hyD, hyY⟩ := hy
      let zy : D := ⟨y,hyD⟩
      have hNative := original_cover_tangent_on_pulled_back_field G ν C e L hL hLO hPoint'
        zy hyL (he y hyL) (hei y hyL) Y
      exact hInjective zy (hNative.trans hyY)
    have hNativeX : X q = j z u := by
      obtain ⟨_, hx⟩ := hXg.self_of_nhds
      exact hx
    have hNativeV : V q = j z v := by
      obtain ⟨_, hx⟩ := hVg.self_of_nhds
      exact hx
    have hNativeW : W q = j z w := by
      obtain ⟨_, hx⟩ := hWg.self_of_nhds
      exact hx
    have hCorrection (Y : VF) (a : E)
        (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) P)))
        (hYg : ∀ᶠ y in 𝓝 z.val, ∃ hy : y ∈ D, Y (φ ⟨y,hy⟩) = j ⟨y,hy⟩ a) :
        leviCivitaFormula g Y X q = j z (Γ z.val u a) := by
      let Z := leviCivitaFormula g Y X
      have hLC := original_native_levi_civita_pullback gc g e L hL z.val hz (he z.val hz) hei hPullMetric
        X Y (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
      have hΓvalue : pull Z z.val = Γ z.val u a := by
        change NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Z z.val) =
          originalCoverChristoffelLinear gc z.val u a
        rw [← hLC, original_model_levi_civita_derivative_add_christoffel]
        change fderiv ℝ (pull Y) z.val (pull X z.val) +
          originalCoverChristoffel gc z.val (pull X z.val) (pull Y z.val) = _
        rw [(hPull Y a hYg).fderiv_eq, (hPull X u hXg).self_of_nhds,
          (hPull Y a hYg).self_of_nhds, original_cover_christoffel_linear_value]
        simp
      have hNative := original_cover_tangent_on_pulled_back_field G ν C e L hL hLO hPoint'
        z hz (he z.val hz) (hei z.val hz) Z
      change j z (pull Z z.val) = Z q at hNative
      rw [hΓvalue] at hNative
      exact hNative.symm
    let Y : Fin 2 → VF := ![V,W]
    let Xs : Fin 3 → VF := Fin.cons X Y
    have hYs (i : Fin 2) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y i p⟩ : TangentBundle (𝓡 4) P)) := by
      fin_cases i
      · exact hV
      · exact hW
    have hXs (i : Fin 3) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Xs i p⟩ : TangentBundle (𝓡 4) P)) q := by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact hX.contMDiffAt
      · exact (hYs k).contMDiffAt
    let σ : P → ℝ := fun p => tensor p (fun i => Y i p)
    have hσDifferentiable : MDifferentiableAt (𝓡 4) 𝓘(ℝ) σ q := by
      let k := extChartAt (𝓡 4) q
      have hq : q ∈ k.source := mem_extChartAt_source q
      have ht : k q ∈ k.target := k.map_source hq
      have hCoord := scalar_tensor_evaluation_in_chart tensor hTensor q Y
        (fun i => (hYs i).contMDiffOn)
      have hAt : ContDiffAt ℝ ∞ (fun y : E => σ (k.symm y)) (k q) :=
        (hCoord (k q) ht).contDiffAt (isOpen_extChartAt_target q |>.mem_nhds ht)
      have hk : ContMDiffAt (𝓡 4) 𝓘(ℝ,E) ∞ k q :=
        contMDiffAt_extChartAt' (n := ∞) (mem_chart_source E q)
      have hGerm : σ =ᶠ[𝓝 q] (fun p => σ (k.symm (k p))) := by
        filter_upwards [(isOpen_extChartAt_source q).mem_nhds hq] with p hp
        rw [k.left_inv hp]
      exact ((hAt.contMDiffAt.comp q hk).congr_of_eventuallyEq hGerm).mdifferentiableAt (by simp)
    have hReadPair (y : D) (a b : E) :
        lift y.val ![a,b] = β (φ y) ![j y a,j y b] := by
      rw [hRead, pair_arguments_map]
    have hσGerm : (σ ∘ e) =ᶠ[𝓝 z.val] (fun y => lift y ![v,w]) := by
      filter_upwards [hVg, hWg, hL.mem_nhds hz] with y hyV hyW hyL
      obtain ⟨hyD, hVvalue⟩ := hyV
      obtain ⟨_, hWvalue⟩ := hyW
      let zy : D := ⟨y,hyD⟩
      change β (e y) (fun i : Fin 2 => (![V,W] i) (e y)) = lift y ![v,w]
      have hargs : (fun i : Fin 2 => (![V,W] i) (e y)) = ![V (e y),W (e y)] := by
        funext i
        fin_cases i <;> rfl
      rw [hargs, hPoint' y hyL, hVvalue, hWvalue]
      exact (hReadPair zy v w).symm
    have hDerivative : Dref σ q (X q) = fderiv ℝ (fun y => lift y ![v,w]) z.val u := by
      have hNatural := original_scalar_directional_derivative_pullback e z.val
        ((he z.val hz).mdifferentiableAt (by simp)) (hei z.val hz) σ
        (show MDifferentiableAt (𝓡 4) 𝓘(ℝ) σ (e z.val) by rwa [hEqPoint]) X
      rw [hEqPoint] at hNatural
      change mvfderiv (𝓡 4) σ q (X q) = _
      rw [← hNatural, mvfderiv, mfderiv_eq_fderiv, hσGerm.fderiv_eq]
      exact congrArg (fderiv ℝ (fun y => lift y ![v,w]) z.val) (hPull X u hXg).self_of_nhds
    have hInput : (fun i => Xs i q) = ![j z u,j z v,j z w] := by
      funext i
      fin_cases i
      · exact hNativeX
      · exact hNativeV
      · exact hNativeW
    have hJet : jetAt ℝ g Dref tensor 1 q ![j z u,j z v,j z w] =
        covariantStep ℝ g Dref 2 (fun Z p => tensor p (fun i => Z i p)) Xs q := by
      rw [← congrFun (firstTensor_full_value ℝ g Dref tensor hTensor q) _, ← hInput]
      exact (covariantStep_eq_firstTensor ℝ g Dref tensor hTensor q Xs hXs).symm
    have hTerms :
        (∑ i : Fin 2, tensor q (fun k =>
          Function.update Y i (leviCivitaFormula g (Y i) X) k q)) =
        β q ![leviCivitaFormula g V X q,W q] + β q ![V q,leviCivitaFormula g W X q] := by
      rw [Fin.sum_univ_two]
      congr 1 <;> apply congrArg (β q) <;> funext k <;> fin_cases k <;> rfl
    rw [hJet]
    change Dref σ q (X q) -
      (∑ i : Fin 2, tensor q (fun k => Function.update Y i (leviCivitaFormula g (Y i) X) k q)) = _
    rw [hDerivative, hTerms, hCorrection V v hV hVg, hCorrection W w hW hWg, hNativeV, hNativeW]
    change _ = fderiv ℝ (fun y => lift y ![v,w]) z.val u -
      lift z.val ![Γ z.val u v,w] - lift z.val ![v,Γ z.val u w]
    rw [hReadPair, hReadPair]
    ring
  · intro Q hQ _ hZero x hx hxQ u v w
    have hNil : (fun y => lift y ![v,w]) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hU.mem_nhds hx, hQ.isClosed.isOpen_compl.mem_nhds hxQ] with y hy hyQ
      rw [hZero y hy hyQ]
      rfl
    change fderiv ℝ (fun y => lift y ![v,w]) x u -
      lift x ![Γ x u v,w] - lift x ![v,Γ x u w] = 0
    rw [hNil.fderiv_eq, hZero x hx hxQ]
    simp

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoverJetIsItsActualCovariantPullback
