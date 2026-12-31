import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric

noncomputable section

open Set Filter Function Topology Manifold Matrix
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

universe u

def ExpectedWholeB2348 : Prop :=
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
      ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let s := extChartAt (𝓡 3) b
        let e := extChartAt (𝓡 4) q
        let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
        let g := S.metricData.metric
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
          (∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
            Gprod z i j =
              ∑ r : Fin 4, ∑ t : Fin 4,
                J z r i * CovariantSobolev.chartMetric g q (coord z) r t * J z t j) ∧
          dG = timeSpaceFirstDerivatives dh ∧
          (∀ i j : Fin 4, christoffelRows (Gprod x) dG 0 i j = 0) ∧
          (∀ out j : Fin 4, christoffelRows (Gprod x) dG out 0 j = 0) ∧
          (∀ out i : Fin 4, christoffelRows (Gprod x) dG out i 0 = 0) ∧
          ∀ out i j : Fin 3,
            christoffelRows (Gprod x) dG out.succ i.succ j.succ =
              CovariantSobolev.christoffel gB b (spatial x) out i j

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000

open KnotHolonomy.Family.KnotComplement (complementOpen)
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

private abbrev EndDomain := UnitS3 × Completion.PositiveTime
private abbrev EndModel := Completion.ambientEndModel
private abbrev Space (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev E3 := Model 3
private abbrev E4 := Model 4
private abbrev I3 := 𝓘(ℝ, E3)
private abbrev I4 := 𝓘(ℝ, E4)
private abbrev IR := 𝓘(ℝ, ℝ)
private abbrev axis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev axis4 := EuclideanSpace.basisFun (Fin 4) ℝ

private def spatialRead : E4 →L[ℝ] E3 :=
  (show E4 →ₗ[ℝ] E3 from
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private def timeRead : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) (𝕜 := ℝ) 0

private theorem spatialRead_axis_zero : spatialRead (axis4 0) = 0 := by
  ext i
  change (axis4 0) i.succ = 0
  simp [axis4, EuclideanSpace.basisFun_apply, Fin.succ_ne_zero]

private theorem spatialRead_axis_succ (i : Fin 3) : spatialRead (axis4 i.succ) = axis3 i := by
  ext j
  change (axis4 i.succ) j.succ = (axis3 i) j
  simp [axis4, axis3, EuclideanSpace.basisFun_apply, Fin.succ_inj]

private theorem timeRead_axis_zero : timeRead (axis4 0) = 1 := by
  change (axis4 0) 0 = 1
  simp [axis4, EuclideanSpace.basisFun_apply]

private theorem timeRead_axis_succ (i : Fin 3) : timeRead (axis4 i.succ) = 0 := by
  change (axis4 i.succ) 0 = 0
  simp [axis4, EuclideanSpace.basisFun_apply, Ne.symm (Fin.succ_ne_zero i)]

private theorem inverseChart_smooth {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
    (a : M) {y : Model d} (hy : y ∈ (extChartAt (𝓡 d) a).target) :
    ContMDiffAt 𝓘(ℝ, Model d) (𝓡 d) ∞ (extChartAt (𝓡 d) a).symm y :=
  (contMDiffWithinAt_extChartAt_symm_target a hy).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 d) a).mem_nhds hy)

private theorem inverseChart_derivative_invertible {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
    (a : M) {y : Model d} (hy : y ∈ (extChartAt (𝓡 d) a).target) :
    (mfderiv 𝓘(ℝ, Model d) (𝓡 d) (extChartAt (𝓡 d) a).symm y).IsInvertible := by
  simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 d) (x := a) hy

private def liftTime (t₀ : Completion.PositiveTime) (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t, ht⟩ else t₀

private theorem liftTime_ambient_germ (t₀ : Completion.PositiveTime) {t : ℝ} (ht : 0 < t) :
    ((Subtype.val : Completion.PositiveTime → ℝ) ∘ liftTime t₀) =ᶠ[𝓝 t] id := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : 0 < s := hs
  simp [liftTime, hs']

private theorem liftTime_smooth (t₀ : Completion.PositiveTime) {t : ℝ} (ht : 0 < t) :
    ContMDiffAt IR IR ∞ (liftTime t₀) t := by
  apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (liftTime t₀) t).mp
  exact contMDiffAt_id.congr_of_eventuallyEq (liftTime_ambient_germ t₀ ht)

private theorem liftTime_derivative (t₀ : Completion.PositiveTime) {t : ℝ} (ht : 0 < t) :
    mfderiv IR IR (liftTime t₀) t = ContinuousLinearMap.id ℝ ℝ := by
  let i : Completion.PositiveTime → ℝ := Subtype.val
  have hiSmooth : ContMDiff IR IR ∞ i :=
    contMDiff_subtype_val (I := IR) (U := Completion.positiveTimeOpen)
  have hi : MDifferentiableAt IR IR i (liftTime t₀ t) := hiSmooth.mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have h := mfderiv_comp_apply t hi ((liftTime_smooth t₀ ht).mdifferentiableAt (by simp)) v
  rw [(liftTime_ambient_germ t₀ ht).mfderiv_eq, mfderiv_id] at h
  change v = mfderiv IR IR i (liftTime t₀ t) (mfderiv IR IR (liftTime t₀) t v) at h
  have hI := actual_open_subtype_inclusion_derivative (E := ℝ) Completion.positiveTimeOpen (liftTime t₀ t)
  exact (h.trans (DFunLike.congr_fun hI _)).symm

private def endParameter {K : Representative} (b : Space K) (t₀ : Completion.PositiveTime)
    (z : E4) : EndDomain :=
  (((extChartAt (𝓡 3) b).symm (spatialRead z)).val, liftTime t₀ (timeRead z))

private theorem parameter_smooth {K : Representative} (b : Space K)
    (t₀ : Completion.PositiveTime) {z : E4}
    (hs : spatialRead z ∈ (extChartAt (𝓡 3) b).target) (ht : 0 < timeRead z) :
    ContMDiffAt I4 EndModel ∞ (endParameter b t₀) z := by
  let L := (Subtype.val : Space K → UnitS3)
  have hL : ContMDiff (𝓡 3) (𝓡 3) ∞ L :=
    contMDiff_subtype_val (U := complementOpen K)
  have hS := (inverseChart_smooth b hs).comp z spatialRead.contDiff.contMDiff.contMDiffAt
  have hT := (liftTime_smooth t₀ ht).comp z timeRead.contDiff.contMDiff.contMDiffAt
  exact (hL.contMDiffAt.comp z hS).prodMk hT

private theorem parameter_derivative {K : Representative} (b : Space K)
    (t₀ : Completion.PositiveTime) {z : E4}
    (hs : spatialRead z ∈ (extChartAt (𝓡 3) b).target) (ht : 0 < timeRead z) (v : E4) :
    mfderiv I4 EndModel (endParameter b t₀) z v =
      (mfderiv I3 (𝓡 3) (extChartAt (𝓡 3) b).symm (spatialRead z) (spatialRead v), timeRead v) := by
  let s := extChartAt (𝓡 3) b
  let L : Space K → UnitS3 := Subtype.val
  let S := s.symm ∘ spatialRead
  let T := liftTime t₀ ∘ timeRead
  have hLSmooth : ContMDiff (𝓡 3) (𝓡 3) ∞ L := contMDiff_subtype_val (U := complementOpen K)
  have hL : MDifferentiableAt (𝓡 3) (𝓡 3) L (S z) := hLSmooth.mdifferentiableAt (by simp)
  have hs' := (inverseChart_smooth b hs).mdifferentiableAt (by simp)
  have htime' := (liftTime_smooth t₀ ht).mdifferentiableAt (by simp)
  have hzS : MDifferentiableAt I4 I3 spatialRead z :=
    spatialRead.differentiable.differentiableAt.mdifferentiableAt
  have hdS : MDifferentiableAt I4 (𝓡 3) S z := hs'.comp z hzS
  have hzT : MDifferentiableAt I4 IR timeRead z :=
    timeRead.differentiable.differentiableAt.mdifferentiableAt
  have hdT : MDifferentiableAt I4 IR T z := htime'.comp z hzT
  have hProd := DFunLike.congr_fun (mfderiv_prodMk (hL.comp z hdS) hdT) v
  change mfderiv I4 EndModel (endParameter b t₀) z v =
    (mfderiv I4 (𝓡 3) (L ∘ S) z v, mfderiv I4 IR T z v) at hProd
  refine hProd.trans (Prod.ext ?_ ?_)
  · have hSpatial := mfderiv_comp_apply z hs' hzS v
    have hLinear := mfderiv_eq_fderiv (𝕜 := ℝ) (f := (spatialRead : E4 → E3)) (x := z)
    change mfderiv I4 I3 spatialRead z = fderiv ℝ spatialRead z at hLinear
    have hRead := DFunLike.congr_fun (hLinear.trans spatialRead.fderiv) v
    have hInc := same_original_boundary_inclusion_derivative_is_identity K (S z)
    exact (mfderiv_comp_apply z hL hdS v).trans <|
      (DFunLike.congr_fun hInc _).trans <|
        hSpatial.trans (congrArg (fun v₃ : E3 => mfderiv I3 (𝓡 3) s.symm (spatialRead z) v₃) hRead)
  · have hTime := mfderiv_comp_apply z htime' hzT v
    have hLinear := mfderiv_eq_fderiv (𝕜 := ℝ) (f := (timeRead : E4 → ℝ)) (x := z)
    change mfderiv I4 IR timeRead z = fderiv ℝ timeRead z at hLinear
    have hRead := DFunLike.congr_fun (hLinear.trans timeRead.fderiv) v
    exact hTime.trans ((DFunLike.congr_fun (liftTime_derivative t₀ ht) _).trans hRead)

private theorem sum_model_basis {d : ℕ} (v : Model d) :
    (∑ r : Fin d, v r • EuclideanSpace.basisFun (Fin d) ℝ r) = v := by
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

private theorem evaluate_frame_sums {d : ℕ} {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (s t : Fin d → ℝ) (v w : Fin d → V) :
    B (∑ r : Fin d, s r • v r) (∑ r : Fin d, t r • w r) =
      ∑ r : Fin d, ∑ j : Fin d, s r * B (v r) (w j) * t j := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  ring

section Charts

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓡 d) ∞ M]

private def inverseFrameMap (a : M) (z : Model d) :
    Model d →L[ℝ] TangentSpace (𝓡 d) ((extChartAt (𝓡 d) a).symm z) :=
  mfderiv 𝓘(ℝ, Model d) (𝓡 d) (extChartAt (𝓡 d) a).symm z

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartFrame_eq_inverseFrameMap (a : M) (z : Model d) (i : Fin d) :
    chartFrame a z i = inverseFrameMap a z (EuclideanSpace.basisFun (Fin d) ℝ i) := rfl

private theorem chart_coordinate_derivative (a : M) (f : E4 → M) {z : E4}
    (hf : MDifferentiableAt I4 (𝓡 d) f z)
    (hz : f z ∈ (extChartAt (𝓡 d) a).source) :
    fderiv ℝ ((extChartAt (𝓡 d) a) ∘ f) z =
      (mfderiv (𝓡 d) 𝓘(ℝ, Model d) (extChartAt (𝓡 d) a) (f z)).comp
        (mfderiv I4 (𝓡 d) f z) := by
  have hz' : f z ∈ (chartAt (Model d) a).source := by
    rw [← extChartAt_source (𝓡 d) a]
    exact hz
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓡 d) hz') hf
  rw [mfderiv_eq_fderiv] at h
  exact h

private theorem chart_coordinate_columns (a : M) (f : E4 → M) {z : E4}
    (hf : MDifferentiableAt I4 (𝓡 d) f z)
    (hz : f z ∈ (extChartAt (𝓡 d) a).source) (u : E4) :
    mfderiv I4 (𝓡 d) f z u =
      ∑ r : Fin d, fderiv ℝ ((extChartAt (𝓡 d) a) ∘ f) z u r •
        chartFrame a ((extChartAt (𝓡 d) a) (f z)) r := by
  let e := extChartAt (𝓡 d) a
  let v := fderiv ℝ (e ∘ f) z u
  let B := inverseFrameMap a (e (f z))
  have hinverse := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 d) (x := a) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinverse
  simp only [chartFrame_eq_inverseFrameMap]
  change mfderiv I4 (𝓡 d) f z u =
    ∑ r : Fin d, v r • B (EuclideanSpace.basisFun (Fin d) ℝ r)
  simp_rw [← B.map_smul]
  rw [← map_sum B, sum_model_basis]
  dsimp only [B, v, inverseFrameMap]
  rw [show fderiv ℝ (e ∘ f) z = _ from chart_coordinate_derivative a f hf hz]
  exact (congrArg (fun L : TangentSpace (𝓡 d) (f z) →L[ℝ] TangentSpace (𝓡 d) (f z) =>
    L (mfderiv I4 (𝓡 d) f z u)) hinverse).symm

private theorem chartMetric_pullback (g : SmoothMetric (n := d) M) (a : M) (f : E4 → M)
    {z : E4} (hf : MDifferentiableAt I4 (𝓡 d) f z)
    (hz : f z ∈ (extChartAt (𝓡 d) a).source) (u v : E4) :
    g.tensor (f z) (mfderiv I4 (𝓡 d) f z u) (mfderiv I4 (𝓡 d) f z v) =
      ∑ r : Fin d, ∑ t : Fin d,
        fderiv ℝ ((extChartAt (𝓡 d) a) ∘ f) z u r *
        CovariantSobolev.chartMetric g a ((extChartAt (𝓡 d) a) (f z)) r t *
        fderiv ℝ ((extChartAt (𝓡 d) a) ∘ f) z v t := by
  let e := extChartAt (𝓡 d) a
  have hp : e.symm (e (f z)) = f z := e.left_inv hz
  rw [chart_coordinate_columns a f hf hz u, chart_coordinate_columns a f hf hz v]
  have hB : (g.tensor (e.symm (e (f z))) : Model d →L[ℝ] Model d →L[ℝ] ℝ) = g.tensor (f z) :=
    congrArg (β := Model d →L[ℝ] Model d →L[ℝ] ℝ) (fun p : M => g.tensor p) hp
  change _ = ∑ r : Fin d, ∑ t : Fin d, fderiv ℝ (e ∘ f) z u r *
    (g.tensor (e.symm (e (f z))) : Model d →L[ℝ] Model d →L[ℝ] ℝ)
      (chartFrame a (e (f z)) r) (chartFrame a (e (f z)) t) * fderiv ℝ (e ∘ f) z v t
  rw [hB]
  exact evaluate_frame_sums (g.tensor (f z)) _ _ (chartFrame a (e (f z))) (chartFrame a (e (f z)))

private theorem chartMetric_isUnit (g : SmoothMetric (n := d) M) (a : M)
    {z : Model d} (hz : z ∈ (extChartAt (𝓡 d) a).target) :
    IsUnit (CovariantSobolev.chartMetric g a z).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    change (starRingEnd ℝ) (CovariantSobolev.chartMetric g a z j i) =
      CovariantSobolev.chartMetric g a z i j
    simp only [starRingEnd_apply, star_trivial]
    exact g.symmetric _ _ _
  · intro v hv
    let L := inverseFrameMap a z
    let w : Model d := WithLp.toLp 2 v
    let B := g.tensor ((extChartAt (𝓡 d) a).symm z)
    have hL : Function.Injective L := (inverseChart_derivative_invertible a hz).injective
    have hw : w ≠ 0 := fun h => hv (WithLp.toLp_injective 2 h)
    have hLw : L w ≠ 0 := fun h => hw (hL (h.trans L.map_zero.symm))
    have hsum : L w = ∑ r : Fin d, v r • chartFrame a z r := by
      rw [← sum_model_basis w, map_sum]
      simp only [map_smul, chartFrame_eq_inverseFrameMap, L, w]
    have heval := evaluate_frame_sums B v v (chartFrame a z) (chartFrame a z)
    rw [← hsum] at heval
    have hgram : star v ⬝ᵥ (CovariantSobolev.chartMetric g a z *ᵥ v) =
        ∑ r : Fin d, ∑ j : Fin d, v r * B (chartFrame a z r) (chartFrame a z j) * v j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
        CovariantSobolev.chartMetric, B, mul_assoc]
    rw [hgram, ← heval]
    exact g.positive _ _ hLw

end Charts

private theorem derivative_matrix_isUnit (L : E4 →L[ℝ] E4)
    (hL : Function.Injective L) : IsUnit (Matrix.of (fun r i => L (axis4 i) r)).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have read (v : Fin 4 → ℝ) (r : Fin 4) :
      ((Matrix.of (fun r i => L (axis4 i) r)) *ᵥ v) r = L (WithLp.toLp 2 v) r := by
    rw [← sum_model_basis (WithLp.toLp 2 v), map_sum]
    change (∑ i : Fin 4, L (axis4 i) r * v i) =
      (∑ i : Fin 4, L ((WithLp.toLp 2 v) i • axis4 i)).ofLp r
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  intro v w eq
  have h : WithLp.toLp 2 v = WithLp.toLp 2 w := hL (by
    ext r
    exact (read v r).symm.trans ((congrFun eq r).trans (read w r)))
  exact (WithLp.toLp_injective 2) h

private theorem product_firstDerivatives (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E4)
    (hd : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => h y i j) (spatialRead x)) :
    (fun k i j : Fin 4 => fderiv ℝ (fun z => timeSpaceBlock 1 (h (spatialRead z)) i j) x (axis4 k)) =
      timeSpaceFirstDerivatives (fun k i j : Fin 3 =>
        fderiv ℝ (fun y => h y i j) (spatialRead x) (axis3 k)) := by
  have hcomp (i j : Fin 3) :
      fderiv ℝ (fun z => h (spatialRead z) i j) x =
        (fderiv ℝ (fun y => h y i j) (spatialRead x)).comp spatialRead := by
    change fderiv ℝ ((fun y => h y i j) ∘ spatialRead) x = _
    rw [fderiv_comp x (hd i j) spatialRead.differentiable.differentiableAt, spatialRead.fderiv]
  funext k i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · refine Fin.cases ?_ (fun c => ?_) k <;> simp [timeSpaceBlock, timeSpaceFirstDerivatives]
  · refine Fin.cases ?_ (fun c => ?_) k <;> simp [timeSpaceBlock, timeSpaceFirstDerivatives]
  · refine Fin.cases ?_ (fun c => ?_) k <;> simp [timeSpaceBlock, timeSpaceFirstDerivatives]
  · refine Fin.cases ?_ (fun c => ?_) k
    · change fderiv ℝ (fun z => h (spatialRead z) a b) x (axis4 0) = 0
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply, spatialRead_axis_zero, map_zero]
    · change fderiv ℝ (fun z => h (spatialRead z) a b) x (axis4 c.succ) =
        fderiv ℝ (fun y => h y a b) (spatialRead x) (axis3 c)
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply, spatialRead_axis_succ]

private theorem product_axes {K : Representative} (gB : SmoothMetric (n := 3) (Space K))
    (b : Space K) (y : E3) (i j : Fin 4) :
    timeRead (axis4 i) * timeRead (axis4 j) +
      gB.tensor ((extChartAt (𝓡 3) b).symm y)
        (inverseFrameMap b y (spatialRead (axis4 i)))
        (inverseFrameMap b y (spatialRead (axis4 j))) =
      timeSpaceBlock 1 (CovariantSobolev.chartMetric gB b y) i j := by
  have hZero : inverseFrameMap b y (0 : E3) = 0 := map_zero (inverseFrameMap b y)
  let β := (extChartAt (𝓡 3) b).symm y
  have hZeroLeft (w : TangentSpace (𝓡 3) β) : gB.tensor β 0 w = 0 :=
    DFunLike.congr_fun (map_zero (gB.tensor β)) w
  have hZeroRight (w : TangentSpace (𝓡 3) β) : gB.tensor β w 0 = 0 :=
    map_zero (gB.tensor β w)
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b' => ?_) j
  · rw [timeRead_axis_zero, spatialRead_axis_zero, hZero, hZeroLeft]
    simp [timeSpaceBlock]
  · rw [timeRead_axis_zero, timeRead_axis_succ, spatialRead_axis_zero, hZero, hZeroLeft]
    simp [timeSpaceBlock]
  · rw [timeRead_axis_zero, timeRead_axis_succ, spatialRead_axis_zero, hZero, hZeroRight]
    simp [timeSpaceBlock]
  · simp only [timeRead_axis_succ, zero_mul, zero_add, spatialRead_axis_succ,
      timeSpaceBlock, Fin.cases_succ, CovariantSobolev.chartMetric, chartFrame_eq_inverseFrameMap]

open KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
open private liftedEnd liftedEnd_eq liftedEnd_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

theorem the_original_end_coordinates_have_their_actual_product_christoffel_rows :
    ExpectedWholeB2348.{u} := by
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp
  let q := ASDGeometry.endPoint G side p hp
  let Kb := ASDGeometry.endKnot (K := K) side
  let b : Space Kb := ASDGeometry.endBoundaryPoint G side p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : E4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let parameter := endParameter b p.2
  let g := S.metricData.metric
  let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
  let h := fun y => CovariantSobolev.chartMetric gB b y
  let Gprod := fun z => timeSpaceBlock 1 (h (spatialRead z))
  let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (axis4 k)
  let dh := fun k i j : Fin 3 => fderiv ℝ (fun z => h z i j) (spatialRead x) (axis3 k)
  obtain ⟨F, B, hFp, hBq, hF, hB, hInv, _, hProduct⟩ :=
    the_original_asd_open_end_metric_has_its_actual_product_germ S hGeom side p ht hp
  let f := F ∘ parameter
  let coord := e ∘ f
  have hBaseSpace : spatialRead x = s b := by
    ext i
    rfl
  have hBaseTime : timeRead x = p.2.val := rfl
  have hPositive : 0 < p.2.val := zero_lt_one.trans ht
  have hSpace : spatialRead x ∈ s.target := by
    rw [hBaseSpace]
    exact mem_extChartAt_target b
  have hTime : 0 < timeRead x := by
    rw [hBaseTime]
    exact hPositive
  have hParam : parameter x = p := by
    apply Prod.ext
    · change (s.symm (spatialRead x)).val = p.1
      rw [hBaseSpace, s.left_inv (mem_extChartAt_source b)]
      rfl
    · change liftTime p.2 (timeRead x) = p.2
      rw [hBaseTime]
      simp [liftTime, hPositive]
  have hFX : f x = q := by
    change F (parameter x) = q
    rw [hParam]
    exact hFp
  have hSourceX : f x ∈ e.source := by
    rw [hFX]
    exact mem_extChartAt_source q
  have hParamSmooth := parameter_smooth b p.2 hSpace hTime
  have hFXSmooth : ContMDiffAt I4 (𝓡 4) ∞ f x := hF.comp_of_eq hParamSmooth hParam
  have hFXDiff := hFXSmooth.mdifferentiableAt (by simp)
  have hCoordSmooth : ContDiffAt ℝ ∞ coord x := by
    have hqsource : f x ∈ (chartAt E4 q).source := by
      rw [← extChartAt_source (𝓡 4) q]
      exact hSourceX
    exact ((contMDiffAt_extChartAt' (I := 𝓡 4) hqsource).comp x hFXSmooth).contDiffAt
  have hParamInjective : Function.Injective (mfderiv I4 EndModel parameter x) := by
    intro v w hvw
    rw [show (mfderiv I4 EndModel parameter x) v = _ from
      parameter_derivative b p.2 hSpace hTime v,
      show (mfderiv I4 EndModel parameter x) w = _ from
        parameter_derivative b p.2 hSpace hTime w] at hvw
    have hvwSpace := (inverseChart_derivative_invertible b hSpace).injective (congrArg Prod.fst hvw)
    have hvwTime := congrArg Prod.snd hvw
    have hvwRead : (show E4 from v).ofLp = (show E4 from w).ofLp := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hvwTime
      · exact congrArg (fun y : E3 => y j) hvwSpace
    exact (WithLp.ofLp_injective 2) hvwRead
  have hFDiff := hF.mdifferentiableAt (by simp)
  have hFInjective : Function.Injective (mfderiv EndModel (𝓡 4) F p) := by
    have hBDiff : MDifferentiableAt (𝓡 4) EndModel B (F p) := by
      rw [hFp]
      exact hB.mdifferentiableAt (by simp)
    have hComp := mfderiv_comp p hBDiff hFDiff
    rw [hInv.mfderiv_eq, mfderiv_id] at hComp
    refine (show Function.LeftInverse (mfderiv (𝓡 4) EndModel B (F p))
      (mfderiv EndModel (𝓡 4) F p) from fun v => ?_).injective
    exact (DFunLike.congr_fun hComp v).symm
  have hJ : IsUnit (Matrix.of (fun r i => fderiv ℝ coord x (axis4 i) r)).det := by
    apply derivative_matrix_isUnit
    rw [show coord = e ∘ f from rfl, chart_coordinate_derivative q f hFXDiff hSourceX]
    have hPDiff : MDifferentiableAt I4 EndModel parameter x :=
      hParamSmooth.mdifferentiableAt (by simp)
    have hfDeriv : mfderiv I4 (𝓡 4) (F ∘ parameter) x =
        (mfderiv EndModel (𝓡 4) F p).comp (mfderiv I4 EndModel parameter x) := by
      apply ContinuousLinearMap.ext
      intro v
      exact mfderiv_comp_apply_of_eq (x := x) hFDiff hPDiff hParam v
    change Function.Injective
      ((mfderiv (𝓡 4) I4 e (f x)).comp (mfderiv I4 (𝓡 4) (F ∘ parameter) x))
    rw [hfDeriv]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓡 4) hSourceX).injective.comp
      (hFInjective.comp hParamInjective)
  have hEnd : ∀ᶠ t in 𝓝 p, ∃ ht' : ASDGeometry.openEndMap (d := disk) side t ∉
      range (Completion.surfaceMap disk), F t = ASDGeometry.endPoint G side t ht' :=
    hProduct.mono fun _ ⟨ht', hval, _⟩ => ⟨ht', hval⟩
  have hLift : F =ᶠ[𝓝 p] liftedEnd G side q :=
    hEnd.mono fun t ⟨ht', hval⟩ => hval.trans (liftedEnd_eq G side q t ht').symm
  have hSmoothNear : ∀ᶠ t in 𝓝 p, ContMDiffAt EndModel (𝓡 4) ∞ F t := by
    filter_upwards [hLift.eventuallyEq_nhds, hEnd] with t hl ⟨ht', _⟩
    exact (liftedEnd_smooth G side q t ht').congr_of_eventuallyEq hl
  have hSourceNear : ∀ᶠ t in 𝓝 p, F t ∈ e.source := by
    have hMem : F p ∈ e.source := hFp.symm ▸ mem_extChartAt_source q
    exact hF.continuousAt.tendsto.eventually ((isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hMem)
  have hParamNear : Tendsto parameter (𝓝 x) (𝓝 p) := by
    have h : Tendsto parameter (𝓝 x) (𝓝 (parameter x)) := hParamSmooth.continuousAt.tendsto
    rwa [hParam] at h
  have hSpaceNear : ∀ᶠ z in 𝓝 x, spatialRead z ∈ s.target :=
    spatialRead.continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_target (I := 𝓡 3) b).mem_nhds hSpace)
  have hTimeNear : ∀ᶠ z in 𝓝 x, 0 < timeRead z :=
    timeRead.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hTime)
  have hGram : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
      Gprod z i j = ∑ r : Fin 4, ∑ t : Fin 4, fderiv ℝ coord z (axis4 i) r *
        CovariantSobolev.chartMetric g q (coord z) r t * fderiv ℝ coord z (axis4 j) t := by
    filter_upwards [hSpaceNear, hTimeNear, hParamNear.eventually hProduct,
      hParamNear.eventually hSmoothNear, hParamNear.eventually hSourceNear] with z hsz htz
      ⟨hsafe, _, _, _, hMetric⟩ hFz hsrc
    intro i j
    have hpz := (parameter_smooth b p.2 hsz htz).mdifferentiableAt (by simp)
    have hFzd := hFz.mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I4 (𝓡 4) f z := hFzd.comp z hpz
    have hRow (v : E4) : mfderiv I4 (𝓡 4) f z v =
        mfderiv EndModel (𝓡 4) F (parameter z)
          (inverseFrameMap b (spatialRead z) (spatialRead v), timeRead v) := by
      change mfderiv I4 (𝓡 4) (F ∘ parameter) z v = _
      rw [mfderiv_comp_apply z hFzd hpz, show mfderiv I4 EndModel parameter z v = _ from
        parameter_derivative b p.2 hsz htz v]
      rfl
    have hBz : ASDGeometry.endBoundaryPoint G side (parameter z) hsafe = s.symm (spatialRead z) :=
      Subtype.ext rfl
    have hMetricAxes :=
      hMetric (inverseFrameMap b (spatialRead z) (spatialRead (axis4 i)), timeRead (axis4 i))
        (inverseFrameMap b (spatialRead z) (spatialRead (axis4 j)), timeRead (axis4 j))
    have hm : g.tensor (f z) (mfderiv I4 (𝓡 4) f z (axis4 i))
        (mfderiv I4 (𝓡 4) f z (axis4 j)) = Gprod z i j := by
      rw [hRow (axis4 i), hRow (axis4 j)]
      refine hMetricAxes.trans ?_
      dsimp only
      rw [hBz, ← BoundaryConeMetric.metric_tensor_apply Kb (n : ℝ) hn]
      exact product_axes gB b (spatialRead z) i j
    exact hm.symm.trans (chartMetric_pullback g q f hfd hsrc (axis4 i) (axis4 j))
  have hhDiff (i j : Fin 3) :
      DifferentiableAt ℝ (fun y => h y i j) (spatialRead x) := by
    have hh := (gB.coefficients_smooth b i j _ hSpace).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) b).mem_nhds hSpace)
    exact hh.differentiableAt (by simp)
  have hD : dG = timeSpaceFirstDerivatives dh := product_firstDerivatives h x hhDiff
  have hhUnit : IsUnit (h (spatialRead x)).det := chartMetric_isUnit gB b hSpace
  obtain ⟨_, _, hOut, hLeft, hRight, hSpatial⟩ :=
    christoffelRows_timeSpace_product 3 (h (spatialRead x)) dh hhUnit
  refine ⟨F, hFp, hEnd, ?_, hCoordSmooth, hJ, hGram, hD, ?_, ?_, ?_, ?_⟩
  · exact congrArg e hFX
  · change ∀ i j : Fin 4, christoffelRows (Gprod x) dG 0 i j = 0
    rw [hD]
    exact hOut
  · change ∀ out j : Fin 4, christoffelRows (Gprod x) dG out 0 j = 0
    rw [hD]
    exact hLeft
  · change ∀ out i : Fin 4, christoffelRows (Gprod x) dG out i 0 = 0
    rw [hD]
    exact hRight
  · intro out i j
    change christoffelRows (Gprod x) dG out.succ i.succ j.succ =
      CovariantSobolev.christoffel gB b (spatialRead x) out i j
    rw [hD, hSpatial out i j, original_christoffel_eq_rows]

end KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
