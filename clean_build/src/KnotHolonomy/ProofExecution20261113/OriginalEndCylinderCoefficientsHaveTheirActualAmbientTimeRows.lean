import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative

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
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCylinderCoefficientsHaveTheirActualAmbientTimeRows

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2376 : Prop :=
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
            ∀ (t : Completion.PositiveTime) (_ht : 1 < t.val) (q : P) (i : Fin 3),
              let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame
                S side (b (q,t)) (off (q,t)) 1
              let N := fun k j l : Fin 4 => jetAt ℝ S.metricData.metric
                (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ)
                (fun p => (β p).toContinuousMultilinearMap) 1 (F (q,t)) ![phys k,phys j,phys l]
              HasDerivAt (fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i))
                (N 0 0 i.succ) t.val

private theorem chart_inclusion_basis {K : Representative} (q : Complement K) (j : Fin 3) :
    let s := extChartAt (𝓡 3) q
    let inc : Complement K → UnitS3 := Subtype.val
    mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val) (s q)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) =
    mfderiv (𝓡 3) (𝓡 3) inc q (chartFrame q (s q) j) := by
  intro s inc
  have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (U := complementOpen K)
  have hs : s q ∈ s.target := mem_extChartAt_target q
  have hInv : ContMDiffAt 𝓘(ℝ,Model 3) (𝓡 3) ∞ s.symm (s q) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q) _ hs).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hs)
  change mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (inc ∘ s.symm) (s q)
    (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
  rw [mfderiv_comp_apply (s q) (hInc.mdifferentiableAt (by simp))
    (hInv.mdifferentiableAt (by simp))]
  change (mfderiv (𝓡 3) (𝓡 3) inc (s.symm (s q))) (chartFrame q (s q) j) = _
  rw [s.left_inv (mem_extChartAt_source q)]

private theorem chart_basis_reconstruct {K : Representative} (q : Complement K)
    (v : TangentSpace (𝓡 3) q) :
    let s := extChartAt (𝓡 3) q
    (∑ j : Fin 3, (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s q v) j •
      chartFrame q (s q) j) = v := by
  intro s
  let Y : VectorField (n := 3) (M := Complement K) := fun _ => v
  have hr := chartFrame_reconstruct q Y (s q) (mem_extChartAt_target q)
  change (∑ j : Fin 3,
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (s.symm (s q))))
      (mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s (s.symm (s q)) v)) j • chartFrame q (s q) j) = v at hr
  rw [s.left_inv (mem_extChartAt_source q)] at hr
  exact hr

/-- The coefficient of the original smooth cylinder slice differentiates to the
ambient covariant time row in the same actual orthonormal end frame. -/
theorem the_original_end_cylinder_coefficients_have_their_actual_ambient_time_rows :
    ExpectedWholeB2376.{u} := by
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
  let X := P × Completion.PositiveTime
  let b : X → UnitS3 × Completion.PositiveTime := fun p => (p.1.val,p.2)
  obtain ⟨off, hBoundary, hF, hdF, hProfile⟩ :=
    OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile.the_original_end_self_dual_field_has_its_actual_smooth_cylinder_profile
      S hGeom hn side
  let F : X → M := fun p => ASDGeometry.endPoint G side (b p) (off p)
  let dF := fun p : X => mfderiv I (𝓡 4) F p
  refine ⟨off, hBoundary, hF, hdF, ?_⟩
  intro β hT hβ
  obtain ⟨hRead, a, hSmooth, hSlice, hEval⟩ := hProfile β hT
  refine ⟨hRead, a, hSmooth, hSlice, hEval, ?_⟩
  intro t ht q i
  let e := patchedConeFrame Kb (n : ℝ) 1
  let p := b (q,t)
  let y := F (q,t)
  let T := fun z => (β z).toContinuousMultilinearMap
  let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame
    S side p (off (q,t)) 1
  let N := fun k j l : Fin 4 => jetAt ℝ S.metricData.metric
    (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ) T 1 y ![phys k,phys j,phys l]
  let slice (s : ℝ) := a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i)
  change HasDerivAt slice (N 0 0 i.succ) t.val
  obtain ⟨Fchart, _, _, _, _, _, hActual, _, hNtime, _, _, _, _, _, hShift, hTime, _⟩ :=
    OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative.the_original_end_self_dual_pulled_rows_have_their_actual_mixed_time_derivative
      S hGeom hn β hT hβ side p ht (off (q,t))
  dsimp only at hActual hNtime hTime
  let s := extChartAt (𝓡 3) q
  let E := extChartAt (𝓡 4) y
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let a3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun j : Fin 3 => z j.succ)
  let x : Model 4 := WithLp.toLp 2 (Fin.cons t.val (s q))
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (spatial z)).val, if hz : 0 < z 0 then ⟨z 0,hz⟩ else t)
  let coord := E ∘ Fchart ∘ parameter
  let J (z : Model 4) (r j : Fin 4) := fderiv ℝ coord z (a4 j) r
  let B (z : Model 4) (r l : Fin 4) := T (E.symm z) ![chartFrame y z r,chartFrame y z l]
  let C (z : Model 4) (j : Fin 3) :=
    ∑ r : Fin 4, ∑ l : Fin 4, J z r 0 * J z l j.succ * B (coord z) r l
  let columns (j k : Fin 3) := (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s q (e q k)) j
  let moveTime (r : ℝ) := x + r • a4 0
  let Dt (k : Fin 3) := ∑ j : Fin 3, columns j k * fderiv ℝ (fun z => C z j) x (a4 0)
  let along (r : ℝ) := ∑ j : Fin 3, columns j i * C (moveTime r) j
  have hN : N 0 0 i.succ = Dt i := hNtime i
  have hD : HasDerivAt along (Dt i) 0 := (hTime i).2
  have hMove (r : ℝ) : spatial (moveTime r) = spatial x ∧ (moveTime r) 0 = x 0 + r := hShift r
  have hxSpace : spatial x = s q := by
    ext j
    rfl
  have hxTime : x 0 = t.val := rfl
  have hMoveContinuous : ContinuousAt moveTime 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hMoveTendsto : Tendsto moveTime (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt, moveTime, zero_smul, add_zero] using hMoveContinuous
  have hRows :
      ∀ᶠ z in 𝓝 x,
        ∃ hz : ASDGeometry.openEndMap (d := disk) side (parameter z) ∉ range (Completion.surfaceMap disk),
          ∀ j : Fin 3,
            let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val) (spatial z) (a3 j)
            C z j = T (ASDGeometry.endPoint G side (parameter z) hz) ![
              ASDGeometry.endVector G side (parameter z) hz (0,1),
              ASDGeometry.endVector G side (parameter z) hz (vy,0)] := hActual
  have hNear := hMoveTendsto.eventually hRows
  have hTimeContinuous : ContinuousAt (fun r : ℝ => t.val + r) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hPos : ∀ᶠ r : ℝ in 𝓝 0, 0 < t.val + r := by
    apply hTimeContinuous.eventually
    apply Ioi_mem_nhds
    change 0 < t.val + 0
    simpa only [add_zero] using (show 0 < t.val from t.property)
  have hAlong : (fun r : ℝ => slice (t.val + r)) =ᶠ[𝓝 0] along := by
    filter_upwards [hNear, hPos] with r hr hPos
    let t' : Completion.PositiveTime := ⟨t.val + r,hPos⟩
    let v (j : Fin 3) := chartFrame q (s q) j
    have hsp : spatial (moveTime r) = s q := (hMove r).1.trans hxSpace
    have htm : (moveTime r) 0 = t'.val := (hMove r).2.trans (congrArg (· + r) hxTime)
    have hparam : parameter (moveTime r) = b (q,t') := by
      have hposMove : 0 < (moveTime r) 0 := htm ▸ hPos
      dsimp only [parameter]
      rw [hsp, s.left_inv (mem_extChartAt_source q), dite_eq_left hposMove]
      exact Prod.ext rfl (Subtype.ext htm)
    have hRowsAt : ∀ j : Fin 3, C (moveTime r) j = a t' q (v j) := by
      let rowAt (p' : UnitS3 × Completion.PositiveTime) (z' : Model 3) : Prop :=
        ∃ hz : ASDGeometry.openEndMap (d := disk) side p' ∉ range (Completion.surfaceMap disk),
          ∀ j : Fin 3,
            let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val) z' (a3 j)
            C (moveTime r) j = T (ASDGeometry.endPoint G side p' hz) ![
              ASDGeometry.endVector G side p' hz (0,1),
              ASDGeometry.endVector G side p' hz (vy,0)]
      have hRows' : rowAt (parameter (moveTime r)) (spatial (moveTime r)) := hr
      rw [hparam, hsp] at hRows'
      obtain ⟨hz, hRows'⟩ := hRows'
      intro j
      have hv := chart_inclusion_basis q j
      have hRow := hRows' j
      dsimp only at hRow
      rw [hv] at hRow
      rw [hSlice t' q (v j), hdF (q,t') (0,1), hdF (q,t') (v j,0)]
      simpa only [map_zero, T, F, ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using hRow
    have hFrame : (∑ j : Fin 3, columns j i • v j) = e q i := chart_basis_reconstruct q (e q i)
    change a (if hs : 0 < t.val + r then ⟨t.val + r,hs⟩ else t) q (e q i) = along r
    rw [dite_eq_left hPos]
    change a t' q (e q i) = ∑ j : Fin 3, columns j i * C (moveTime r) j
    rw [← hFrame, map_sum]
    simp only [map_smul, smul_eq_mul, hRowsAt]
  have hAtZero := (hD.congr_of_eventuallyEq hAlong).congr_deriv hN.symm
  have hShifted : HasDerivAt (fun s : ℝ => slice (t.val + (s - t.val))) (N 0 0 i.succ) t.val :=
    HasDerivAt.comp_sub_const t.val t.val (by simpa only [sub_self] using hAtZero)
  have hTranslate (s : ℝ) : t.val + (s - t.val) = s := by rw [add_comm, sub_add_cancel]
  simpa only [hTranslate] using hShifted

end KnotHolonomy.ProofExecution20261113.OriginalEndCylinderCoefficientsHaveTheirActualAmbientTimeRows

