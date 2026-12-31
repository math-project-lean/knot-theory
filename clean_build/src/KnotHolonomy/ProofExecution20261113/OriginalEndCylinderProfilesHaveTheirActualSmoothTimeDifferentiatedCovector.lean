import KnotHolonomy.ProofExecution20261113.OriginalEndCylinderCoefficientsHaveTheirActualAmbientTimeRows
import KnotHolonomy.ProofExecution20261113.OriginalEndPositiveTimeProfileHasItsActualCutoffExtension
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

open private nativeChartField_smoothAt
  from KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCylinderProfilesHaveTheirActualSmoothTimeDifferentiatedCovector

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2383 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions → ∀ hn : (n : ℝ) ≠ 0,
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let I := Completion.ambientEndModel
    ∀ side : Bool,
      let Kb := ASDGeometry.endKnot (K := K) side
      let P := Complement Kb
      let X := P × Completion.PositiveTime
      let b := fun p : X => (p.1.val,p.2)
      ∃ off : ∀ p : X, ASDGeometry.openEndMap (d := disk) side (b p) ∉
          range (Completion.surfaceMap disk),
        let F := fun p : X => ASDGeometry.endPoint G side (b p) (off p)
        let dF := fun p : X => mfderiv I (𝓡 4) F p
        (∀ p, ASDGeometry.endBoundaryPoint G side (b p) (off p) = p.1) ∧
        ContMDiff I (𝓡 4) ∞ F ∧
        (∀ (p : X) (v : TangentSpace I p),
          dF p v = ASDGeometry.endVector G side (b p) (off p)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → UnitS3) p.1 v.1,v.2)) ∧
        ∀ (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
          (∀ p, ASDGeometry.hodgeAt G S.metricData.metric p (β p) = β p) →
          let e := patchedConeFrame Kb (n : ℝ) 1
          let read := fun (i : Fin 3) (p : X) =>
            β (F p) ![dF p (0,1),dF p (e p.1 i,0)]
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (read i)) ∧
          ∃ a : (t : Completion.PositiveTime) → (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
            (∀ t, SmoothTensor ℝ
              (fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
                (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a t q))) ∧
            (∀ t q (v : TangentSpace (𝓡 3) q),
              a t q v = β (F (q,t)) ![dF (q,t) (0,1),dF (q,t) (v,0)]) ∧
            (∀ t q i, a t q (e q i) = read i (q,t)) ∧
            let readDt := fun (i : Fin 3) (p : X) =>
              deriv (fun s : ℝ => read i (p.1, if hs : 0 < s then ⟨s,hs⟩ else p.2)) p.2.val
            let timeCoefficient := fun (t : Completion.PositiveTime) (q : P) (i : Fin 3) =>
              deriv (fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i)) t.val
            (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (readDt i)) ∧
            ∃ aDt : (t : Completion.PositiveTime) → (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
              (∀ t q, aDt t q = ∑ i : Fin 3, timeCoefficient t q i • patchedConeCoframe Kb (n : ℝ) 1 q i) ∧
              (∀ t, SmoothTensor ℝ
                (fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
                  (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (aDt t q))) ∧
              (∀ t q i, aDt t q (e q i) = readDt i (q,t) ∧
                aDt t q (e q i) = timeCoefficient t q i) ∧
              ∀ (t : Completion.PositiveTime) (_ht : 1 < t.val) (q : P) (i : Fin 3),
                let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame
                  S side (b (q,t)) (off (q,t)) 1
                let N := fun k j l : Fin 4 => jetAt ℝ S.metricData.metric
                  (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ)
                  (fun p => (β p).toContinuousMultilinearMap) 1 (F (q,t)) ![phys k,phys j,phys l]
                HasDerivAt (fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i))
                  (N 0 0 i.succ) t.val ∧ aDt t q (e q i) = N 0 0 i.succ

private abbrev Time := Completion.PositiveTime
private abbrev Cylinder (K : Representative) := Complement K × Time

private def timePartial {K : Representative} (f : Cylinder K → ℝ) (p : Cylinder K) : ℝ :=
  deriv (fun s : ℝ => f (p.1, if hs : 0 < s then ⟨s,hs⟩ else p.2)) p.2.val

private theorem timePartial_smooth {K : Representative} (f : Cylinder K → ℝ)
    (hf : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ (timePartial f) := by
  intro p
  let P := Complement K
  let t := p.2.val
  have ht : 0 < t := p.2.property
  let bump : ContDiffBump t := ⟨t / 4,t / 2,by linarith,by linarith⟩
  let lo := t - t / 2
  let hi := t + t / 2
  have hlo : 0 < lo := by dsimp [lo]; linarith
  have hband : lo < hi := by dsimp [lo, hi]; linarith
  have hcut (s : ℝ) (hs : s ∉ Ioo lo hi) : bump s = 0 := by
    apply bump.zero_of_le_dist
    by_contra! h
    have hd : |s - t| < t / 2 := by simpa only [bump, Real.dist_eq] using h
    rcases abs_lt.mp hd with ⟨hl, hr⟩
    exact hs ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  let xDt (s : ℝ) (q : P) : ℝ :=
    if hs : 0 < s then
      bump s • deriv (fun r : ℝ => f (q, if hr : 0 < r then ⟨r,hr⟩ else ⟨s,hs⟩)) s +
      deriv (bump : ℝ → ℝ) s • f (q,⟨s,hs⟩)
    else 0
  have hExt : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry xDt) :=
    (OriginalEndPositiveTimeProfileHasItsActualCutoffExtension.originalEndPositiveTimeProfile_hasActualCutoffExtension
      f hf bump bump.contDiff lo hi hlo hband hcut).2.1
  have hTime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun p : Cylinder K => p.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hReverse : ContMDiff Completion.ambientEndModel (𝓘(ℝ,ℝ).prod (𝓡 3)) ∞
      (fun p : Cylinder K => (p.2.val,p.1)) :=
    hTime.prodMk contMDiff_fst
  have hSmooth := (hExt.comp hReverse) p
  apply hSmooth.congr_of_eventuallyEq
  have hNear : ∀ᶠ z : Cylinder K in 𝓝 p, z.2.val ∈ Metric.ball t bump.rIn :=
    (hTime p).continuousAt.eventually (Metric.ball_mem_nhds t bump.rIn_pos)
  filter_upwards [hNear] with z hz
  have hOne : bump z.2.val = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hLoc : (bump : ℝ → ℝ) =ᶠ[𝓝 z.2.val] fun _ => 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with s hs
    exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
  have hZero : deriv (bump : ℝ → ℝ) z.2.val = 0 := hLoc.deriv_eq.trans (deriv_const _ _)
  have hPos : 0 < z.2.val := z.2.property
  change timePartial f z = xDt z.2.val z.1
  simp only [xDt, timePartial, dite_eq_left hPos, hOne, hZero, one_smul, zero_smul, add_zero]

private def covectorFromRows (K : Representative) (n : ℕ)
    (c : Fin 3 → Cylinder K → ℝ) (t : Time) (q : Complement K) :
    TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  ∑ i : Fin 3, c i (q,t) • patchedConeCoframe K (n : ℝ) 1 q i

private theorem covectorFromRows_smooth (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (c : Fin 3 → Cylinder K → ℝ)
    (hc : ∀ i, ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ (c i)) (t : Time) :
    SmoothTensor ℝ (fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (covectorFromRows K n c t q)) := by
  apply (original_smooth_iff_chart ℝ _).mpr
  intro a γ z hz
  let e := extChartAt (𝓡 3) a
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnear := (isOpen_extChartAt_target (I := 𝓡 3) a).mem_nhds hz
  have hq : ContMDiffAt 𝓘(ℝ, Model 3) (𝓡 3) ∞ e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) a) z hz).contMDiffAt hnear
  let X : Model 3 → TangentBundle (𝓡 3) (Complement K) :=
    fun y => ⟨e.symm y, chartFrame a y (γ 0)⟩
  have hX : ContMDiffAt 𝓘(ℝ, Model 3) (𝓡 3).tangent ∞ X z := by
    have hf := (nativeChartField_smoothAt a (B (γ 0)) (e.map_target hz)).comp z hq
    apply hf.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact congrArg (fun v => (⟨e.symm y,v⟩ : TangentBundle (𝓡 3) (Complement K)))
      (nativeChartCoordinateField_inverseChart (𝓡 3) a (B (γ 0)) hy).symm
  have hPair : ContMDiffAt 𝓘(ℝ, Model 3) Completion.ambientEndModel ∞
      (fun y => (e.symm y,t)) z := hq.prodMk contMDiffAt_const
  have hSum : ContMDiffAt 𝓘(ℝ, Model 3) 𝓘(ℝ,ℝ) ∞
      (fun y => ∑ i : Fin 3, c i (e.symm y,t) *
        patchedConeCoframe K (n : ℝ) 1 (e.symm y) i (chartFrame a y (γ 0))) z := by
    apply contMDiffAt_finsetSum
    intro i _
    exact (((hc i) (e.symm z,t)).comp z hPair).mul
      (((patchedConeCoframe_contMDiff K hn 1 i) (X z)).comp z hX)
  simpa only [ContinuousMultilinearMap.ofSubsingleton_apply_apply, covectorFromRows,
    sum_apply, smul_apply, smul_eq_mul] using
    hSum.contDiffAt.contDiffWithinAt

private theorem covectorFromRows_eval (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (c : Fin 3 → Cylinder K → ℝ) (t : Time) (q : Complement K) (i : Fin 3) :
    covectorFromRows K n c t q (patchedConeFrame K (n : ℝ) 1 q i) = c i (q,t) := by
  classical
  simp only [covectorFromRows, sum_apply, smul_apply,
    patchedConeCoframe_frame K hn, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The original time derivative coefficients assemble in the actual dual frame
into a smooth covector on each fixed spatial slice. -/
theorem the_original_end_cylinder_profiles_have_their_actual_smooth_time_differentiated_covector :
    ExpectedWholeB2383.{u} := by
  classical
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let I := Completion.ambientEndModel
  intro side
  let Kb := ASDGeometry.endKnot (K := K) side
  let P := Complement Kb
  let X := Cylinder Kb
  let b : X → UnitS3 × Time := fun p => (p.1.val,p.2)
  obtain ⟨off, hBoundary, hF, hdF, hProfile⟩ :=
    OriginalEndCylinderCoefficientsHaveTheirActualAmbientTimeRows.the_original_end_cylinder_coefficients_have_their_actual_ambient_time_rows
      S hGeom hn side
  let F : X → M := fun p => ASDGeometry.endPoint G side (b p) (off p)
  let dF := fun p : X => mfderiv I (𝓡 4) F p
  refine ⟨off, hBoundary, hF, hdF, ?_⟩
  intro β hT hβ
  obtain ⟨hRead, a, hSmooth, hSlice, hEval, hTime⟩ := hProfile β hT hβ
  let e := patchedConeFrame Kb (n : ℝ) 1
  let read (i : Fin 3) (p : X) :=
    β (F p) ![dF p (0,1), dF p (e p.1 i,0)]
  let readDt (i : Fin 3) (p : X) := timePartial (read i) p
  let timeCoefficient (t : Time) (q : P) (i : Fin 3) :=
    deriv (fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i)) t.val
  have hDt (i : Fin 3) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (readDt i) :=
    timePartial_smooth (read i) (hRead i)
  have hCoefficient (t : Time) (q : P) (i : Fin 3) : readDt i (q,t) = timeCoefficient t q i := by
    apply congrArg (fun f : ℝ → ℝ => deriv f t.val)
    funext s
    exact (hEval _ q i).symm
  let aDt := covectorFromRows Kb n readDt
  have hDtEval (t : Time) (q : P) (i : Fin 3) : aDt t q (e q i) = readDt i (q,t) :=
    covectorFromRows_eval Kb n hn readDt t q i
  refine ⟨hRead, a, hSmooth, hSlice, hEval, hDt, aDt, ?_, ?_, ?_, ?_⟩
  · intro t q
    change (∑ i : Fin 3, readDt i (q,t) • patchedConeCoframe Kb (n : ℝ) 1 q i) =
      ∑ i : Fin 3, timeCoefficient t q i • patchedConeCoframe Kb (n : ℝ) 1 q i
    simp only [hCoefficient]
  · exact covectorFromRows_smooth Kb n hn readDt hDt
  · intro t q i
    exact ⟨hDtEval t q i, (hDtEval t q i).trans (hCoefficient t q i)⟩
  · intro t ht q i
    have h := hTime t ht q i
    exact ⟨h, (hDtEval t q i).trans ((hCoefficient t q i).trans h.deriv)⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndCylinderProfilesHaveTheirActualSmoothTimeDifferentiatedCovector

