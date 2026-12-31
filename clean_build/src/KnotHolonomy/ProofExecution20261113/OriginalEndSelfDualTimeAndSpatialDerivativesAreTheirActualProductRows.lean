import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFirstJetUsesItsActualPulledProductRows
import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualTimeAndSpatialDerivativesAreTheirActualProductRows

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2364 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    ∀ hn : (n : ℝ) ≠ 0,
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let End := UnitS3 × Completion.PositiveTime
      let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2
        (fun i : Fin 3 => z i.succ)
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let T := fun q => (β q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let s := extChartAt (𝓡 3) b
        let e := extChartAt (𝓡 4) q
        let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
        let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
        let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
        let a3 := EuclideanSpace.basisFun (Fin 3) ℝ
        let parameter : Model 4 → End := fun z =>
          ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
        ∃ F : End → P,
          F p = q ∧
          (∀ᶠ z in 𝓝 p,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk),
              F z = ASDGeometry.endPoint G side z hz) ∧
          let coord := e ∘ F ∘ parameter
          let J : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z r i =>
            fderiv ℝ coord z (a4 i) r
          let h := fun y => CovariantSobolev.chartMetric gB b y
          let Gprod := fun z => timeSpaceBlock 1 (h (spatial z))
          let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (a4 k)
          let dh := fun k i j : Fin 3 => fderiv ℝ (fun z => h z i j) (spatial x) (a3 k)
          coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ IsUnit (J x).det ∧
          let B := fun (y : Model 4) (i j : Fin 4) =>
            T (e.symm y) ![chartFrame q y i,chartFrame q y j]
          let pull := fun (z : Model 4) (i j : Fin 4) =>
            ∑ r : Fin 4, ∑ t : Fin 4, J z r i * J z t j * B (coord z) r t
          let a := fun (z : Model 4) (j : Fin 3) => pull z 0 j.succ
          (∀ᶠ z in 𝓝 x,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side (parameter z) ∉
                range (Completion.surfaceMap disk),
              ∀ j : Fin 3,
                let qz := ASDGeometry.endPoint G side (parameter z) hz
                let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val)
                  (spatial z) (a3 j)
                a z j = T qz ![
                  ASDGeometry.endVector G side (parameter z) hz (0,1),
                  ASDGeometry.endVector G side (parameter z) hz (vy,0)]) ∧
          let spatialColumns : Matrix (Fin 3) (Fin 3) ℝ := fun j i =>
            (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s b
              (SphereIntegration.patchedConeFrame Kb (n : ℝ) 1 b i)) j
          let L := timeSpaceBlock 1 spatialColumns
          let V := fun i : Fin 4 => ∑ r : Fin 4, J x r i • chartFrame q (coord x) r
          let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
          (∀ i : Fin 4, phys i = ∑ j : Fin 4, L j i • V j) ∧
          let H := fun out i j : Fin 3 => CovariantSobolev.christoffel gB b (spatial x) out i j
          let Dt := fun i : Fin 3 => ∑ j : Fin 3,
            spatialColumns j i * fderiv ℝ (fun z => a z j) x (a4 0)
          let Dy := fun k i : Fin 3 => ∑ j : Fin 3, ∑ l : Fin 3,
            spatialColumns j k * spatialColumns l i *
              (fderiv ℝ (fun z => a z l) x (a4 j.succ) -
                ∑ t : Fin 3, H t j l * a x t)
          let N := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j]
          (∀ i : Fin 3, N 0 0 i.succ = Dt i) ∧
          (∀ k i : Fin 3, N k.succ 0 i.succ = Dy k i) ∧
          let σ := ASDGeometry.endTimeSign side
          let rot : Fin 3 → ℝ := ![Dy 1 2 - Dy 2 1,Dy 2 0 - Dy 0 2,Dy 0 1 - Dy 1 0]
          let div := -(∑ i : Fin 3, Dy i i)
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, N j j i)
          δ 0 = -div ∧
          (∀ i : Fin 3, δ i.succ = -(Dt i - σ * rot i)) ∧
          (∑ i : Fin 4, δ i ^ 2) =
            (∑ i : Fin 3, (Dt i - σ * rot i) ^ 2) + div ^ 2

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFirstJetUsesItsActualPulledProductRows
open KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows

open private spatialRead timeRead spatialRead_axis_zero spatialRead_axis_succ
  timeRead_axis_zero timeRead_axis_succ endParameter liftTime parameter_smooth parameter_derivative
  inverseChart_smooth inverseChart_derivative_invertible sum_model_basis chart_coordinate_columns
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private liftedEnd liftedEnd_eq liftedEnd_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
open private eval_pair_sum
  from KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFirstJetUsesItsActualPulledProductRows

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 8000000

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Axis (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
private abbrev ParamModel := 𝓘(ℝ, Model 4)
private abbrev EndModel := Completion.ambientEndModel

private def modelColumn (M : Mat4) (i : Fin 4) : Model 4 :=
  WithLp.toLp 2 (fun r => M r i)

private theorem chartColumn_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (q : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (J L₁ L₂ : Mat4) (hJ : IsUnit J.det)
    (h : ∀ i : Fin 4, (∑ j : Fin 4, L₁ j i • (∑ r : Fin 4, J r j • chartFrame q z r)) =
      ∑ j : Fin 4, L₂ j i • (∑ r : Fin 4, J r j • chartFrame q z r)) :
    L₁ = L₂ := by
  let H : Model 4 →L[ℝ] Model 4 :=
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm z
  have hH := (inverseChart_derivative_invertible q hz).injective
  have hCol (j : Fin 4) : (∑ r : Fin 4, J r j • chartFrame q z r) =
      H (modelColumn J j) := by
    change (∑ r : Fin 4, J r j • H (Axis 4 r)) = _
    simp_rw [← H.map_smul]
    rw [← map_sum H]
    exact congrArg H (sum_model_basis (modelColumn J j))
  have hSum (L : Mat4) (i : Fin 4) :
      (∑ j : Fin 4, L j i • (∑ r : Fin 4, J r j • chartFrame q z r)) =
        H (modelColumn (J * L) i) := by
    simp_rw [hCol, ← H.map_smul]
    rw [← map_sum H]
    apply congrArg H
    apply WithLp.ofLp_injective 2
    funext r
    let read : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) (𝕜 := ℝ) r
    change read (∑ j : Fin 4, L j i • modelColumn J j) = _
    rw [map_sum]
    simp_rw [map_smul]
    change (∑ j : Fin 4, L j i * J r j) = ∑ j : Fin 4, J r j * L j i
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hProduct : J * L₁ = J * L₂ := by
    ext r i
    have hEQ := (hSum L₁ i).symm.trans ((h i).trans (hSum L₂ i))
    exact congrArg (fun w : Model 4 => w r) (hH hEQ)
  have hCancel := congrArg (fun A : Mat4 => J⁻¹ * A) hProduct
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hJ] using hCancel

private theorem contractTime (S : Mat3) (f : Fin 4 → ℝ) :
    (∑ j : Fin 4, timeSpaceBlock 1 S j 0 * f j) = f 0 := by
  rw [Fin.sum_univ_succ]
  simp only [timeSpaceBlock, Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

private theorem contractSpace (S : Mat3) (i : Fin 3) (f : Fin 4 → ℝ) :
    (∑ j : Fin 4, timeSpaceBlock 1 S j i.succ * f j) = ∑ t : Fin 3, S t i * f t.succ := by
  rw [Fin.sum_univ_succ]
  simp only [timeSpaceBlock, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]

private theorem tripleTime (S : Mat3) (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 3) :
    let L := timeSpaceBlock 1 S
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, L a 0 * L b 0 * L c i.succ * C a b c) =
      ∑ j : Fin 3, S j i * C 0 0 j.succ := by
  intro L
  calc
    _ = ∑ a : Fin 4, L a 0 * ∑ b : Fin 4, L b 0 *
          ∑ c : Fin 4, L c i.succ * C a b c := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      change (∑ a : Fin 4, timeSpaceBlock 1 S a 0 * _) = _
      rw [contractTime, contractTime, contractSpace]

private theorem tripleSpace (S : Mat3) (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (k i : Fin 3) :
    let L := timeSpaceBlock 1 S
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, L a k.succ * L b 0 * L c i.succ * C a b c) =
      ∑ j : Fin 3, ∑ l : Fin 3, S j k * S l i * C j.succ 0 l.succ := by
  intro L
  calc
    _ = ∑ a : Fin 4, L a k.succ * ∑ b : Fin 4, L b 0 *
          ∑ c : Fin 4, L c i.succ * C a b c := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      change (∑ a : Fin 4, timeSpaceBlock 1 S a k.succ * _) = _
      rw [contractSpace]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [contractTime, contractSpace, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      exact (mul_assoc _ _ _).symm

private def signedRows (N : Fin 4 → Fin 4 → Fin 4 → ℝ) (σ : ℝ)
    (Dt : Fin 3 → ℝ) (Dy : Fin 3 → Fin 3 → ℝ) : Prop :=
  let rot : Fin 3 → ℝ := ![Dy 1 2 - Dy 2 1, Dy 2 0 - Dy 0 2, Dy 0 1 - Dy 1 0]
  let div := -(∑ i : Fin 3, Dy i i)
  let δ := fun i : Fin 4 => -(∑ j : Fin 4, N j j i)
  δ 0 = -div ∧
    (∀ i : Fin 3, δ i.succ = -(Dt i - σ * rot i)) ∧
    (∑ i : Fin 4, δ i ^ 2) = (∑ i : Fin 3, (Dt i - σ * rot i) ^ 2) + div ^ 2

/-- The original covariant time-space coefficients use the actual product
parameterization and the cone-frame columns of its spatial chart. -/
theorem the_original_end_self_dual_time_and_spatial_derivatives_are_their_actual_product_rows :
    ExpectedWholeB2364.{u} := by
  classical
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro β hT hβ side p ht hp
  let T := fun q => (β q).toContinuousMultilinearMap
  let g := S.metricData.metric
  let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let q := ASDGeometry.endPoint G side p hp
  let Kb := ASDGeometry.endKnot (K := K) side
  let b : Complement Kb := ASDGeometry.endBoundaryPoint G side p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let parameter := endParameter b p.2
  let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
  let h := fun y => CovariantSobolev.chartMetric gB b y
  let Gprod := fun z => timeSpaceBlock 1 (h (spatialRead z))
  let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (Axis 4 k)
  obtain ⟨F, hFp, hFnear, hCoord, hSmooth, hJac, _hGram, _hDeriv, hZeroOut, hZeroLeft,
      hZeroRight, hSpatial, _hC, L₀, hL₀, hR, _hSignedR⟩ :=
    the_original_end_self_dual_first_jet_uses_its_actual_pulled_product_rows S hGeom hn β hT hβ side p ht hp
  let f := F ∘ parameter
  let coord := e ∘ f
  let J (z : Model 4) : Mat4 := fun r i => fderiv ℝ coord z (Axis 4 i) r
  let Γ := fun l i j => christoffelRows (Gprod x) dG l i j
  have hΓOut (i j : Fin 4) : Γ 0 i j = 0 := hZeroOut i j
  have hΓLeft (l j : Fin 4) : Γ l 0 j = 0 := hZeroLeft l j
  have hΓRight (l i : Fin 4) : Γ l i 0 = 0 := hZeroRight l i
  have hΓSpace (l i j : Fin 3) : Γ l.succ i.succ j.succ =
      CovariantSobolev.christoffel gB b (spatialRead x) l i j := hSpatial l i j
  let B := fun (y : Model 4) (i j : Fin 4) =>
    T (e.symm y) ![chartFrame q y i, chartFrame q y j]
  let pull := fun z i j => ∑ r : Fin 4, ∑ t : Fin 4, J z r i * J z t j * B (coord z) r t
  let a := fun (z : Model 4) (j : Fin 3) => pull z 0 j.succ
  let C := fun k i j : Fin 4 => fderiv ℝ (fun z => pull z i j) x (Axis 4 k) -
    ∑ l : Fin 4, (Γ l k i * pull x l j + Γ l k j * pull x i l)
  let V := fun i : Fin 4 => ∑ r : Fin 4, J x r i • chartFrame q (coord x) r
  let phys := actualEndMetricFrame S side p hp 1
  let cone := SphereIntegration.patchedConeFrame Kb (n : ℝ) 1 b
  let toChart (v : TangentSpace (𝓡 3) b) : Model 3 :=
    mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s b v
  let Scol : Mat3 := fun j i => (toChart (cone i)) j
  let L := timeSpaceBlock 1 Scol
  let N := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j]
  have hBaseSpace : spatialRead x = s b := by
    ext i
    rfl
  have hBaseTime : timeRead x = p.2.val := rfl
  have hPositive : 0 < p.2.val := zero_lt_one.trans ht
  have hSpace : spatialRead x ∈ s.target := by
    rw [hBaseSpace]
    exact mem_extChartAt_target b
  have hTime : 0 < timeRead x := hBaseTime.symm ▸ hPositive
  have hParam : parameter x = p := by
    apply Prod.ext
    · change (s.symm (spatialRead x)).val = p.1
      rw [hBaseSpace, s.left_inv (mem_extChartAt_source b)]
      rfl
    · change liftTime p.2 (timeRead x) = p.2
      rw [hBaseTime]
      simp [liftTime, hPositive]
  have hParamSmooth := parameter_smooth b p.2 hSpace hTime
  have hParamNear : Tendsto parameter (𝓝 x) (𝓝 p) := by
    have hHere : Tendsto parameter (𝓝 x) (𝓝 (parameter x)) := hParamSmooth.continuousAt.tendsto
    rwa [hParam] at hHere
  obtain ⟨Fmetric, _Fback, _hMetricAt, _hBackAt, _hMetricSmooth, _hBackSmooth,
      _hForwardInv, _hBackwardInv, hMetricNear⟩ :=
    the_original_asd_open_end_metric_has_its_actual_product_germ S hGeom side p ht hp
  have hSame : F =ᶠ[𝓝 p] Fmetric := by
    filter_upwards [hFnear, hMetricNear] with y ⟨_, hy⟩ ⟨_, hm, _⟩
    exact hy.trans hm.symm
  have hLift : F =ᶠ[𝓝 p] liftedEnd G side q :=
    hFnear.mono fun y ⟨hy, hFy⟩ => hFy.trans (liftedEnd_eq G side q y hy).symm
  have hFs := (liftedEnd_smooth G side q p hp).congr_of_eventuallyEq hLift
  have hEndNear : ∀ᶠ y in 𝓝 p, ∃ hy : ASDGeometry.openEndMap (d := disk) side y ∉
      range (Completion.surfaceMap disk),
      F y = ASDGeometry.endPoint G side y hy ∧ ContMDiffAt EndModel (𝓡 4) ∞ F y ∧
        ∀ v : TangentSpace EndModel y, mfderiv EndModel (𝓡 4) F y v =
          ASDGeometry.endVector G side y hy v := by
    filter_upwards [hSame.eventuallyEq_nhds, hLift.eventuallyEq_nhds, hMetricNear] with
      y hSamey hLifty ⟨hy, hMy, _, hDerivative, _⟩
    refine ⟨hy, hSamey.eq_of_nhds.trans hMy,
      (liftedEnd_smooth G side q y hy).congr_of_eventuallyEq hLifty, ?_⟩
    intro v
    exact (DFunLike.congr_fun (hSamey.mfderiv_eq (I := EndModel) (I' := 𝓡 4)) v).trans (hDerivative v)
  have hSourceP : F p ∈ e.source := hFp.symm ▸ mem_extChartAt_source q
  have hSourceNear : ∀ᶠ y in 𝓝 p, F y ∈ e.source :=
    hFs.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hSourceP)
  have hSpaceNear : ∀ᶠ z in 𝓝 x, spatialRead z ∈ s.target :=
    spatialRead.continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_target (I := 𝓡 3) b).mem_nhds hSpace)
  have hTimeNear : ∀ᶠ z in 𝓝 x, 0 < timeRead z :=
    timeRead.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hTime)
  have hPhysicalNear : ∀ᶠ z in 𝓝 x,
      ∃ hz : ASDGeometry.openEndMap (d := disk) side (parameter z) ∉ range (Completion.surfaceMap disk),
      ∀ j : Fin 3,
        let qz := ASDGeometry.endPoint G side (parameter z) hz
        let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val) (spatialRead z) (Axis 3 j)
        a z j = T qz ![ASDGeometry.endVector G side (parameter z) hz (0,1),
          ASDGeometry.endVector G side (parameter z) hz (vy,0)] := by
    filter_upwards [hSpaceNear, hTimeNear, hParamNear.eventually hEndNear,
      hParamNear.eventually hSourceNear] with z hsz htz ⟨hz, hFz, hFsz, hFD⟩ hSrc
    refine ⟨hz, ?_⟩
    intro j qz vy
    have hpz := (parameter_smooth b p.2 hsz htz).mdifferentiableAt (by simp)
    have hfd := (hFsz.mdifferentiableAt (by simp)).comp z hpz
    have hColumn (i : Fin 4) :
        (∑ r : Fin 4, J z r i • chartFrame q (coord z) r) =
          ASDGeometry.endVector G side (parameter z) hz
            (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) s.symm (spatialRead z) (spatialRead (Axis 4 i)),
              timeRead (Axis 4 i)) := by
      calc
        _ = mfderiv ParamModel (𝓡 4) f z (Axis 4 i) :=
          (chart_coordinate_columns q f hfd hSrc (Axis 4 i)).symm
        _ = _ := by
          change mfderiv ParamModel (𝓡 4) (F ∘ parameter) z (Axis 4 i) = _
          rw [mfderiv_comp_apply z (hFsz.mdifferentiableAt (by simp)) hpz,
            parameter_derivative b p.2 hsz htz]
          exact hFD _
    have hTimeColumn : (∑ r : Fin 4, J z r 0 • chartFrame q (coord z) r) =
        ASDGeometry.endVector G side (parameter z) hz (0,1) := by
      simpa only [spatialRead_axis_zero, timeRead_axis_zero, map_zero] using hColumn 0
    have hIncluded : vy =
        mfderiv 𝓘(ℝ,Model 3) (𝓡 3) s.symm (spatialRead z) (Axis 3 j) := by
      let inc : Complement Kb → UnitS3 := Subtype.val
      have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc := contMDiff_subtype_val
      change mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (inc ∘ s.symm) (spatialRead z) (Axis 3 j) = _
      rw [mfderiv_comp_apply (spatialRead z) (hInc.mdifferentiableAt (by simp))
        ((inverseChart_smooth b hsz).mdifferentiableAt (by simp))]
      exact DFunLike.congr_fun
        (OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity
          Kb (s.symm (spatialRead z))) _
    have hSpatialColumn : (∑ r : Fin 4, J z r j.succ • chartFrame q (coord z) r) =
        ASDGeometry.endVector G side (parameter z) hz (vy,0) := by
      rw [hIncluded]
      simpa only [spatialRead_axis_succ, timeRead_axis_succ] using hColumn j.succ
    have hqz : e.symm (coord z) = qz := (e.left_inv hSrc).trans hFz
    calc
      a z j = T (e.symm (coord z))
        ![∑ r : Fin 4, J z r 0 • chartFrame q (coord z) r,
          ∑ r : Fin 4, J z r j.succ • chartFrame q (coord z) r] :=
        (eval_pair_sum (T (e.symm (coord z))).toMultilinearMap
          (fun r => J z r 0) (fun r => J z r j.succ)
          (chartFrame q (coord z)) (chartFrame q (coord z))).symm
      _ = _ := by rw [hTimeColumn, hSpatialColumn, hqz]
  have hFpSrc : f x ∈ e.source := by
    change F (parameter x) ∈ e.source
    rwa [hParam]
  have hFdp (v : TangentSpace EndModel p) : mfderiv EndModel (𝓡 4) F p v =
      ASDGeometry.endVector G side p hp v := by
    obtain ⟨_, _, _, hDerivative⟩ := hEndNear.self_of_nhds
    exact hDerivative v
  let Apply : Model 4 →L[ℝ] Model 4 := mfderiv ParamModel (𝓡 4) f x
  have hApplyAxis (i : Fin 4) : Apply (Axis 4 i) = V i :=
    chart_coordinate_columns q f ((hFs.comp_of_eq hParamSmooth hParam).mdifferentiableAt (by simp))
      hFpSrc (Axis 4 i)
  have hApply (v : Model 4) : Apply v = ASDGeometry.endVector G side p hp
      (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) s.symm (s b) (spatialRead v), timeRead v) := by
    change mfderiv ParamModel (𝓡 4) (F ∘ parameter) x v = _
    rw [mfderiv_comp_apply_of_eq (x := x) (hFs.mdifferentiableAt (by simp))
      (hParamSmooth.mdifferentiableAt (by simp)) hParam v, parameter_derivative b p.2 hSpace hTime,
      hBaseSpace]
    exact hFdp _
  have hCombine (i : Fin 4) : (∑ j : Fin 4, L j i • V j) = Apply (modelColumn L i) := by
    simp_rw [← hApplyAxis, ← Apply.map_smul]
    rw [← map_sum Apply]
    exact congrArg Apply (sum_model_basis (modelColumn L i))
  have hBack (v : TangentSpace (𝓡 3) b) :
      mfderiv 𝓘(ℝ,Model 3) (𝓡 3) s.symm (s b) (toChart v) = v := by
    have he := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓡 3) (x := b) (mem_extChartAt_source b)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at he
    exact DFunLike.congr_fun he v
  have hFrame (i : Fin 4) : phys i = ∑ j : Fin 4, L j i • V j := by
    rw [hCombine, hApply]
    refine Fin.cases ?_ (fun k => ?_) i
    · have hS0 : spatialRead (modelColumn L 0) = 0 := by
        ext j
        rfl
      have hT0 : timeRead (modelColumn L 0) = 1 := rfl
      rw [hS0, hT0, map_zero]
      rfl
    · have hSk : spatialRead (modelColumn L k.succ) = toChart (cone k) := by
        ext j
        rfl
      have hTk : timeRead (modelColumn L k.succ) = 0 := rfl
      rw [hSk, hTk, hBack]
      rfl
  have hCenter : coord x = e q := hCoord
  have hTarget : coord x ∈ e.target := by
    rw [hCenter]
    exact mem_extChartAt_target q
  have hL : L₀ = L :=
    chartColumn_unique q (coord x) hTarget (J x) L₀ L hJac
      (fun i => (hL₀ i).symm.trans (hFrame i))
  rw [hL] at hR
  let H := fun out i j : Fin 3 => CovariantSobolev.christoffel gB b (spatialRead x) out i j
  let Dt := fun i : Fin 3 => ∑ j : Fin 3, Scol j i * fderiv ℝ (fun z => a z j) x (Axis 4 0)
  let Dy := fun k i : Fin 3 => ∑ j : Fin 3, ∑ l : Fin 3, Scol j k * Scol l i *
    (fderiv ℝ (fun z => a z l) x (Axis 4 j.succ) - ∑ t : Fin 3, H t j l * a x t)
  have hCTime (l : Fin 3) : C 0 0 l.succ = fderiv ℝ (fun z => a z l) x (Axis 4 0) := by
    change _ - (∑ t : Fin 4, (Γ t 0 0 * pull x t l.succ + Γ t 0 l.succ * pull x 0 t)) = _
    simp only [hΓLeft, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
    rfl
  have hCSpace (j l : Fin 3) : C j.succ 0 l.succ =
      fderiv ℝ (fun z => a z l) x (Axis 4 j.succ) - ∑ t : Fin 3, H t j l * a x t := by
    change _ - (∑ t : Fin 4, (Γ t j.succ 0 * pull x t l.succ + Γ t j.succ l.succ * pull x 0 t)) = _
    simp only [hΓRight, zero_mul, zero_add]
    rw [Fin.sum_univ_succ, hΓOut, zero_mul, zero_add]
    simp only [hΓSpace]
    rfl
  have hDt (i : Fin 3) : N 0 0 i.succ = Dt i := by
    calc
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, L a 0 * L b 0 * L c i.succ * C a b c :=
        (hR 0 0 i.succ).symm
      _ = ∑ j : Fin 3, Scol j i * C 0 0 j.succ := tripleTime Scol C i
      _ = Dt i := by simp only [Dt, hCTime]
  have hDy (k i : Fin 3) : N k.succ 0 i.succ = Dy k i := by
    calc
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, L a k.succ * L b 0 * L c i.succ * C a b c :=
        (hR k.succ 0 i.succ).symm
      _ = ∑ j : Fin 3, ∑ l : Fin 3, Scol j k * Scol l i * C j.succ 0 l.succ := tripleSpace Scol C k i
      _ = Dy k i := by simp only [Dy, hCSpace]
  refine ⟨F, hFp, hFnear, hCoord, hSmooth, hJac, hPhysicalNear, hFrame, hDt, hDy, ?_⟩
  have hSigned := (the_same_scalar_self_dual_end_jet_has_its_actual_codifferential_rows
    S hGeom β hT hβ side p ht hp).2.2
  change signedRows N (ASDGeometry.endTimeSign side) Dt Dy
  have hDtF : Dt = fun i => N 0 0 i.succ := (funext hDt).symm
  have hDyF : Dy = fun k i => N k.succ 0 i.succ := (funext fun k => funext (hDy k)).symm
  rw [hDtF, hDyF]
  exact hSigned

end KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualTimeAndSpatialDerivativesAreTheirActualProductRows
