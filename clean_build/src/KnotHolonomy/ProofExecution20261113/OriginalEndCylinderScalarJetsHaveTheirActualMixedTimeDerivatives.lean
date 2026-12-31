import KnotHolonomy.ProofExecution20261113.OriginalEndCylinderProfilesHaveTheirActualSmoothTimeDifferentiatedCovector
import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative

noncomputable section

open Set Filter Function Topology Manifold Bundle Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement

open private spatialRead timeRead spatialRead_axis_zero timeRead_axis_zero
  spatialRead_axis_succ timeRead_axis_succ inverseChart_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private line_hasDerivAt
  from KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative
open private chart_basis_reconstruct
  from KnotHolonomy.ProofExecution20261113.OriginalEndCylinderCoefficientsHaveTheirActualAmbientTimeRows

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2386 : Prop :=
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
              (∀ (t : Completion.PositiveTime) (_ht : 1 < t.val) (q : P) (i : Fin 3),
                let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame
                  S side (b (q,t)) (off (q,t)) 1
                let N := fun k j l : Fin 4 => jetAt ℝ S.metricData.metric
                  (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ)
                  (fun p => (β p).toContinuousMultilinearMap) 1 (F (q,t)) ![phys k,phys j,phys l]
                HasDerivAt (fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t) q (e q i))
                  (N 0 0 i.succ) t.val ∧ aDt t q (e q i) = N 0 0 i.succ) ∧
              let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
              let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
              let tensor := fun (v : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ) (q : P) =>
                ContinuousMultilinearMap.ofSubsingleton ℝ
                  (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (v q)
              let J := fun (t : Completion.PositiveTime) (q : P) (i j : Fin 3) =>
                jetAt ℝ gB D (tensor (a t)) 1 q ![e q i,e q j]
              let JDt := fun (t : Completion.PositiveTime) (q : P) (i j : Fin 3) =>
                jetAt ℝ gB D (tensor (aDt t)) 1 q ![e q i,e q j]
              let curl := fun (H : Fin 3 → Fin 3 → ℝ) =>
                ![H 1 2 - H 2 1,H 2 0 - H 0 2,H 0 1 - H 1 0]
              let div := fun (H : Fin 3 → Fin 3 → ℝ) => -(∑ i : Fin 3, H i i)
              (∀ (t : Completion.PositiveTime), 1 < t.val → ∀ (q : P) (i j : Fin 3),
                HasDerivAt (fun s : ℝ => J (if hs : 0 < s then ⟨s,hs⟩ else t) q i j)
                  (JDt t q i j) t.val) ∧
              (∀ (t : Completion.PositiveTime), 1 < t.val → ∀ (q : P) (i : Fin 3),
                HasDerivAt (fun s : ℝ => curl (J (if hs : 0 < s then ⟨s,hs⟩ else t) q) i)
                  (curl (JDt t q) i) t.val) ∧
              ∀ (t : Completion.PositiveTime), 1 < t.val → ∀ q : P,
                HasDerivAt (fun s : ℝ => div (J (if hs : 0 < s then ⟨s,hs⟩ else t) q))
                  (div (JDt t q)) t.val

private abbrev Time := Completion.PositiveTime
private abbrev P (K : Representative) := Complement K
private abbrev Covector (K : Representative) := ∀ q : P K, TangentSpace (𝓡 3) q →L[ℝ] ℝ
private abbrev Axis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev Axis4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev Rows := Model 4 → Fin 3 → ℝ

private def positiveGerm (t : Time) (s : ℝ) : Time :=
  if hs : 0 < s then ⟨s,hs⟩ else t

private def rankOne {K : Representative} (a : Covector K) (q : P K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

private def actualJet (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Covector K) (q : P K) (i j : Fin 3) : ℝ :=
  jetAt ℝ (BoundaryConeMetric.metric K (n : ℝ) hn)
    (trivialNativeCovariantDerivative (M := P K) (𝓡 3) ℝ) (rankOne a) 1 q
    ![patchedConeFrame K (n : ℝ) 1 q i, patchedConeFrame K (n : ℝ) 1 q j]

private def chartCoefficient {K : Representative} (q : P K) (a : Covector K)
    (z : Model 3) : Model 3 →L[ℝ] ℝ :=
  let s := extChartAt (𝓡 3) q
  (a (s.symm z)).comp (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) s.symm z)

private def jointRows {K : Representative} (q : P K) (t : Time)
    (a : Time → Covector K) : Rows :=
  fun z j => chartCoefficient q (a (positiveGerm t (timeRead z))) (spatialRead z) (Axis3 j)

private def timeRows (C : Rows) : Rows :=
  fun z j => fderiv ℝ (fun w => C w j) z (Axis4 0)

private def frameColumns (K : Representative) (n : ℕ) (q : P K) (j i : Fin 3) : ℝ :=
  (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) (extChartAt (𝓡 3) q) q
    (patchedConeFrame K (n : ℝ) 1 q i)) j

private def spaceRows (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (q : P K)
    (x : Model 4) (C : Rows) (z : Model 4) (i j : Fin 3) : ℝ :=
  ∑ r : Fin 3, ∑ l : Fin 3, frameColumns K n q r i * frameColumns K n q l j *
    (fderiv ℝ (fun w => C w l) z (Axis4 r.succ) -
      ∑ o : Fin 3, christoffel (BoundaryConeMetric.metric K (n : ℝ) hn)
        q (spatialRead x) o r l * C z o)

private theorem line_tendsto (z v : Model 4) :
    Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
  have h : ContinuousAt (fun r : ℝ => z + r • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  simpa only [ContinuousAt, zero_smul, add_zero] using h

private theorem line_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → ℝ} {x : W} (h : DifferentiableAt ℝ f x) (v : W) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt x v) (by simp)

private theorem time_axis (z : Model 4) (r : ℝ) :
    spatialRead (z + r • Axis4 0) = spatialRead z ∧
      timeRead (z + r • Axis4 0) = timeRead z + r := by
  constructor
  · rw [map_add, map_smul, spatialRead_axis_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, timeRead_axis_zero, smul_eq_mul, mul_one]

private theorem spatial_axis (z : Model 4) (r : ℝ) (j : Fin 3) :
    spatialRead (z + r • Axis4 j.succ) = spatialRead z + r • Axis3 j ∧
      timeRead (z + r • Axis4 j.succ) = timeRead z := by
  constructor
  · rw [map_add, map_smul, spatialRead_axis_succ]
  · rw [map_add, map_smul, timeRead_axis_succ, smul_zero, add_zero]

private theorem chart_inclusion_basis {K : Representative} (q : P K) (y : Model 3)
    (hy : y ∈ (extChartAt (𝓡 3) q).target) (j : Fin 3) :
    let s := extChartAt (𝓡 3) q
    let inc : P K → UnitS3 := Subtype.val
    mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun w => (s.symm w).val) y (Axis3 j) =
      mfderiv (𝓡 3) (𝓡 3) inc (s.symm y) (chartFrame q y j) := by
  intro s inc
  have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (U := complementOpen K)
  change mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (inc ∘ s.symm) y (Axis3 j) = _
  rw [mfderiv_comp_apply y (hInc.mdifferentiableAt (by simp))
    ((inverseChart_smooth q hy).mdifferentiableAt (by simp))]
  rfl

private theorem frame_derivative {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a aDt : Time → Covector K) (u fallback : Time) (q : P K)
    (h : ∀ i : Fin 3, HasDerivAt
      (fun s : ℝ => a (positiveGerm u s) q (patchedConeFrame K (n : ℝ) 1 q i))
      (aDt u q (patchedConeFrame K (n : ℝ) 1 q i)) u.val)
    (v : TangentSpace (𝓡 3) q) :
    HasDerivAt (fun s : ℝ => a (positiveGerm fallback s) q v) (aDt u q v) u.val := by
  let e := patchedConeFrame K (n : ℝ) 1 q
  let c := fun i => patchedConeCoframe K (n : ℝ) 1 q i v
  have hv : (∑ i : Fin 3, c i • e i) = v := patchedConeFrame_expansion K hn 1 q v
  have hValue (A : TangentSpace (𝓡 3) q →L[ℝ] ℝ) :
      A v = ∑ i : Fin 3, c i * A (e i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg A hv).symm
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 3, c i * a (positiveGerm u s) q (e i))
      (∑ i : Fin 3, c i * aDt u q (e i)) u.val :=
    HasDerivAt.fun_sum (fun i _ => (h i).const_mul (c i))
  have hd : HasDerivAt (fun s : ℝ => a (positiveGerm u s) q v) (aDt u q v) u.val := by
    simpa only [← hValue] using hsum
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < u.val from u.property)] with s hs
  change 0 < s at hs
  simp only [positiveGerm, dite_eq_left hs]

private theorem differentiable_rows_near (C : Rows) (x : Model 4)
    (hC : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => C z j) x) :
    ∀ᶠ z in 𝓝 x, ∀ j : Fin 3, DifferentiableAt ℝ (fun w => C w j) z := by
  apply Filter.eventually_all.mpr
  intro j
  have h : ContDiffAt ℝ 1 (fun z => C z j) x := (hC j).of_le (by simp)
  exact (h.eventually (by simp)).mono (fun _ hz => hz.differentiableAt one_ne_zero)

private theorem timeRows_germ {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : P K) (t : Time) (x : Model 4) (C : Rows) (a aDt : Time → Covector K)
    (hx : 1 < timeRead x)
    (hC : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => C z j) x)
    (hJoint : ∀ᶠ z in 𝓝 x, ∀ j : Fin 3, C z j = jointRows q t a z j)
    (hFrame : ∀ (v : Time), 1 < v.val → ∀ (y : P K) (i : Fin 3),
      HasDerivAt (fun s : ℝ => a (positiveGerm v s) y (patchedConeFrame K (n : ℝ) 1 y i))
        (aDt v y (patchedConeFrame K (n : ℝ) 1 y i)) v.val) :
    ∀ᶠ z in 𝓝 x, ∀ j : Fin 3, timeRows C z j = jointRows q t aDt z j := by
  have hHigh : ∀ᶠ z in 𝓝 x, 1 < timeRead z :=
    timeRead.continuous.continuousAt.eventually (Ioi_mem_nhds hx)
  filter_upwards [hHigh, differentiable_rows_near C x hC, hJoint.eventually_nhds] with z hz hzDiff hzJoint
  intro j
  let v := positiveGerm t (timeRead z)
  let s := extChartAt (𝓡 3) q
  let y := s.symm (spatialRead z)
  let w := chartFrame q (spatialRead z) j
  have hv : v.val = timeRead z := by
    have hpos : 0 < timeRead z := zero_lt_one.trans hz
    simp only [v, positiveGerm, dite_eq_left hpos]
  have hvHigh : 1 < v.val := hv ▸ hz
  have hd := frame_derivative n hn a aDt v t y (hFrame v hvHigh y) w
  have hAtTime : HasDerivAt (fun u : ℝ => a (positiveGerm t u) y w)
      (aDt v y w) (timeRead z) := by rw [← hv]; exact hd
  have hAtZero : HasDerivAt (fun r : ℝ => a (positiveGerm t (timeRead z + r)) y w)
      (aDt v y w) 0 :=
    HasDerivAt.comp_const_add (timeRead z) 0 (by simpa only [add_zero] using hAtTime)
  have hg : (fun r : ℝ => C (z + r • Axis4 0) j) =ᶠ[𝓝 0]
      fun r => a (positiveGerm t (timeRead z + r)) y w := by
    filter_upwards [(line_tendsto z (Axis4 0)).eventually hzJoint] with r hr
    have h := hr j
    change C (z + r • Axis4 0) j =
      chartCoefficient q (a (positiveGerm t (timeRead (z + r • Axis4 0))))
        (spatialRead (z + r • Axis4 0)) (Axis3 j) at h
    rw [(time_axis z r).1, (time_axis z r).2] at h
    exact h
  exact (line_derivative (hzDiff j) (Axis4 0)).deriv.symm.trans
    (hAtZero.congr_of_eventuallyEq hg).deriv

private theorem tensor_pair_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => W) ℝ) (v : Fin 3 → W) (c d : Fin 3 → ℝ) :
    T ![∑ i : Fin 3, c i • v i,∑ j : Fin 3, d j • v j] =
      ∑ i : Fin 3, ∑ j : Fin 3, c i * d j * T ![v i,v j] := by
  let linearize : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => W) ℝ ≃L[ℝ] (W →L[ℝ] ℝ) :=
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ W (0 : Fin 1)).symm.toContinuousLinearEquiv
  let L : W →L[ℝ] W →L[ℝ] ℝ := linearize.toContinuousLinearMap.comp T.curryLeft
  have hL (x y : W) : L x y = T ![x,y] := by
    change T (Fin.cons x (fun _ : Fin 1 => y)) = T ![x,y]
    apply congrArg T
    funext i
    fin_cases i <;> rfl
  calc
    _ = L (∑ i : Fin 3, c i • v i) (∑ j : Fin 3, d j • v j) := (hL _ _).symm
    _ = ∑ i : Fin 3, c i * L (v i) (∑ j : Fin 3, d j • v j) := by
      rw [map_sum L, _root_.sum_apply]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum (L (v i)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, hL, mul_assoc]

private theorem spaceRows_eq_jet {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : P K) (t : Time) (x z : Model 4) (C : Rows) (a : Time → Covector K)
    (hx : spatialRead x = extChartAt (𝓡 3) q q)
    (hz : spatialRead z = extChartAt (𝓡 3) q q)
    (hGerm : ∀ᶠ w in 𝓝 z, ∀ l : Fin 3, C w l = jointRows q t a w l)
    (hDiff : ∀ l : Fin 3, DifferentiableAt ℝ (fun w => C w l) z)
    (hSmooth : ∀ u, SmoothTensor ℝ (rankOne (a u))) (i j : Fin 3) :
    spaceRows K n hn q x C z i j = actualJet K n hn (a (positiveGerm t (timeRead z))) q i j := by
  let s := extChartAt (𝓡 3) q
  let y := s q
  let v := positiveGerm t (timeRead z)
  let A := chartCoefficient q (a v)
  let H := christoffel (BoundaryConeMetric.metric K (n : ℝ) hn) q y
  let V : Fin 3 → Model 3 := chartFrame q y
  have hChart :=
    OriginalEndScalarOneFormCurlIsItsActualChartDerivative.the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative
      K n hn (a v) (hSmooth v) q
  have hGood : y ∈ s.target := mem_extChartAt_target q
  have hASmooth : ContDiffOn ℝ ∞ A s.target := hChart.1
  have hA : DifferentiableAt ℝ A y :=
    ((hASmooth y hGood).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hGood)).differentiableAt (by simp)
  have hVal (l : Fin 3) : C z l = A y (Axis3 l) := by
    have h := hGerm.self_of_nhds l
    change C z l = A (spatialRead z) (Axis3 l) at h
    rw [hz] at h
    exact h
  have hDer (r l : Fin 3) :
      fderiv ℝ (fun w => C w l) z (Axis4 r.succ) = fderiv ℝ A y (Axis3 r) (Axis3 l) := by
    have hd := hA.clm_apply (differentiableAt_const (c := Axis3 l) (x := y))
    have hNear : (fun d : ℝ => C (z + d • Axis4 r.succ) l) =ᶠ[𝓝 0]
        fun d => A (y + d • Axis3 r) (Axis3 l) := by
      filter_upwards [(line_tendsto z (Axis4 r.succ)).eventually hGerm] with d hd
      have h := hd l
      change C (z + d • Axis4 r.succ) l = chartCoefficient q
        (a (positiveGerm t (timeRead (z + d • Axis4 r.succ))))
        (spatialRead (z + d • Axis4 r.succ)) (Axis3 l) at h
      rw [(spatial_axis z d r).1, (spatial_axis z d r).2, hz] at h
      exact h
    have he := (line_derivative (hDiff l) (Axis4 r.succ)).deriv.symm.trans
      ((line_derivative hd (Axis3 r)).congr_of_eventuallyEq hNear).deriv
    have happly := fderiv_clm_apply hA (differentiableAt_const (c := Axis3 l) (x := y))
    rw [happly, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at he
    exact he.trans ((fderiv ℝ A y).flip_apply (Axis3 r) (Axis3 l))
  let g := BoundaryConeMetric.metric K (n : ℝ) hn
  let D := trivialNativeCovariantDerivative (M := P K) (𝓡 3) ℝ
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 3) ℝ :=
    FirstCovariantTensor.firstTensor ℝ g D (rankOne (a v)) (hSmooth v) q
  have hTValue : ⇑T = fun w => jetAt ℝ g D (rankOne (a v)) 1 q w :=
    FirstCovariantTensor.firstTensor_full_value ℝ g D (rankOne (a v)) (hSmooth v) q
  have hJet (r l : Fin 3) :
      T ![V r,V l] = fderiv ℝ A y (Axis3 r) (Axis3 l) -
        ∑ o : Fin 3, H o r l * A y (Axis3 o) :=
    (congrFun hTValue ![V r,V l]).trans (hChart.2.1 r l)
  have hFrame (l : Fin 3) :
      (∑ k : Fin 3, frameColumns K n q k l • V k) = patchedConeFrame K (n : ℝ) 1 q l :=
    chart_basis_reconstruct q (patchedConeFrame K (n : ℝ) 1 q l)
  calc
    spaceRows K n hn q x C z i j =
        ∑ r : Fin 3, ∑ l : Fin 3, frameColumns K n q r i * frameColumns K n q l j *
          T ![V r,V l] := by
      unfold spaceRows
      rw [hx]
      simp only [hDer, hVal, hJet, H, y, s]
    _ = T ![∑ r : Fin 3, frameColumns K n q r i • V r,
        ∑ l : Fin 3, frameColumns K n q l j • V l] := (tensor_pair_sum (W := Model 3) T V _ _).symm
    _ = actualJet K n hn (a v) q i j := by
      rw [hFrame i, hFrame j]
      exact congrFun hTValue _

/-- The same scalar cylinder covectors give the original mixed time derivatives
of their native first jet and its physical curl and divergence rows. -/
theorem the_original_end_cylinder_scalar_jets_have_their_actual_mixed_time_derivatives :
    ExpectedWholeB2386.{u} := by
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
  let X := P Kb × Time
  let b : X → UnitS3 × Time := fun p => (p.1.val,p.2)
  obtain ⟨off, hBoundary, hF, hdF, hProfile⟩ :=
    OriginalEndCylinderProfilesHaveTheirActualSmoothTimeDifferentiatedCovector.the_original_end_cylinder_profiles_have_their_actual_smooth_time_differentiated_covector
      S hGeom hn side
  let F : X → M := fun p => ASDGeometry.endPoint G side (b p) (off p)
  let dF := fun p : X => mfderiv I (𝓡 4) F p
  refine ⟨off, hBoundary, hF, hdF, ?_⟩
  intro β hT hβ
  obtain ⟨hRead, a, hSmooth, hSlice, hEval, hReadDt, aDt, hFormula, hSmoothDt, hEvalDt, hTime⟩ :=
    hProfile β hT hβ
  let e := patchedConeFrame Kb (n : ℝ) 1
  refine ⟨hRead, a, hSmooth, hSlice, hEval, hReadDt, aDt, hFormula, hSmoothDt, hEvalDt, hTime, ?_⟩
  have hFrameDt (v : Time) (hv : 1 < v.val) (q : P Kb) (i : Fin 3) :
      HasDerivAt (fun s : ℝ => a (positiveGerm v s) q (e q i)) (aDt v q (e q i)) v.val :=
    (hTime v hv q i).1.congr_deriv (hTime v hv q i).2.symm
  have hJet (t : Time) (ht : 1 < t.val) (q : P Kb) (i j : Fin 3) :
      HasDerivAt (fun s : ℝ => actualJet Kb n hn (a (positiveGerm t s)) q i j)
        (actualJet Kb n hn (aDt t) q i j) t.val := by
    let p := b (q,t)
    let y := F (q,t)
    let T := fun w => (β w).toContinuousMultilinearMap
    obtain ⟨Fchart, _, _, _, _, _, hActual, _, _, _, _, _, _, hSmoothRows, _, _, hMixed, _⟩ :=
      OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative.the_original_end_self_dual_pulled_rows_have_their_actual_mixed_time_derivative
        S hGeom hn β hT hβ side p ht (off (q,t))
    let s := extChartAt (𝓡 3) q
    let E := extChartAt (𝓡 4) y
    let x : Model 4 := WithLp.toLp 2 (Fin.cons t.val (s q))
    let parameter : Model 4 → UnitS3 × Time := fun z =>
      ((s.symm (spatialRead z)).val, positiveGerm t (timeRead z))
    let coord := E ∘ Fchart ∘ parameter
    let J (z : Model 4) (r j : Fin 4) := fderiv ℝ coord z (Axis4 j) r
    let B (z : Model 4) (r l : Fin 4) := T (E.symm z) ![chartFrame y z r,chartFrame y z l]
    let C : Rows := fun z j =>
      ∑ r : Fin 4, ∑ l : Fin 4, J z r 0 * J z l j.succ * B (coord z) r l
    let moveTime (r : ℝ) := x + r • Axis4 0
    have hxSpace : spatialRead x = s q := by ext j; rfl
    have hxTime : timeRead x = t.val := rfl
    have hC : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => C z j) x := hSmoothRows
    have hAlongC (i j : Fin 3) :
        HasDerivAt (fun r => spaceRows Kb n hn q x C (moveTime r) i j)
          (spaceRows Kb n hn q x (timeRows C) x i j) 0 := (hMixed i j).2
    have hRows :
        ∀ᶠ z in 𝓝 x,
          ∃ hz : ASDGeometry.openEndMap (d := disk) side (parameter z) ∉ range (Completion.surfaceMap disk),
            ∀ l : Fin 3,
              let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun w => (s.symm w).val) (spatialRead z) (Axis3 l)
              C z l = T (ASDGeometry.endPoint G side (parameter z) hz) ![
                ASDGeometry.endVector G side (parameter z) hz (0,1),
                ASDGeometry.endVector G side (parameter z) hz (vy,0)] := hActual
    have hChartNear : ∀ᶠ z in 𝓝 x, spatialRead z ∈ s.target := by
      have hNear := (isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (mem_extChartAt_target q)
      change s.target ∈ 𝓝 (s q) at hNear
      rw [← hxSpace] at hNear
      exact spatialRead.continuous.continuousAt.eventually hNear
    have hJoint : ∀ᶠ z in 𝓝 x, ∀ l : Fin 3, C z l = jointRows q t a z l := by
      filter_upwards [hRows, hChartNear] with z hz hTarget
      obtain ⟨hz, hActual⟩ := hz
      intro l
      let q' := s.symm (spatialRead z)
      let t' := positiveGerm t (timeRead z)
      let v := chartFrame q (spatialRead z) l
      have hRow := hActual l
      dsimp only at hRow
      rw [chart_inclusion_basis q (spatialRead z) hTarget l] at hRow
      change C z l = a t' q' v
      rw [hSlice t' q' v, hdF (q',t') (0,1), hdF (q',t') (v,0)]
      simpa only [map_zero, T, F, ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using hRow
    have hHigh : 1 < timeRead x := hxTime ▸ ht
    have hDt := timeRows_germ n hn q t x C a aDt hHigh hC hJoint hFrameDt
    have hDiffDt (l : Fin 3) : DifferentiableAt ℝ (fun z => timeRows C z l) x := by
      let eval : (Model 4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Axis4 0)
      exact eval.differentiableAt.comp x
        (((hC l).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have hBaseTime : positiveGerm t (timeRead x) = t := by
      apply Subtype.ext
      simp only [hxTime, positiveGerm, dite_eq_left (show 0 < t.val from t.property)]
    have hTargetDt :
        spaceRows Kb n hn q x (timeRows C) x i j = actualJet Kb n hn (aDt t) q i j := by
      have hJ := spaceRows_eq_jet n hn q t x x (timeRows C) aDt hxSpace hxSpace hDt hDiffDt hSmoothDt i j
      simpa only [hBaseTime] using hJ
    have hAlong : (fun r : ℝ => actualJet Kb n hn (a (positiveGerm t (t.val + r))) q i j)
        =ᶠ[𝓝 0] fun r => spaceRows Kb n hn q x C (moveTime r) i j := by
      have hPath : Tendsto moveTime (𝓝 0) (𝓝 x) := line_tendsto x (Axis4 0)
      filter_upwards [hPath.eventually hJoint.eventually_nhds,
        hPath.eventually (differentiable_rows_near C x hC)] with r hr hrDiff
      have hSpace : spatialRead (moveTime r) = s q := (time_axis x r).1.trans hxSpace
      have hTime : timeRead (moveTime r) = t.val + r :=
        (time_axis x r).2.trans (congrArg (· + r) hxTime)
      rw [← hTime]
      exact (spaceRows_eq_jet n hn q t x (moveTime r) C a hxSpace hSpace hr hrDiff hSmooth i j).symm
    have hAtZero := ((hAlongC i j).congr_of_eventuallyEq hAlong).congr_deriv hTargetDt
    have hShifted : HasDerivAt
        (fun r : ℝ => actualJet Kb n hn (a (positiveGerm t (t.val + (r - t.val)))) q i j)
        (actualJet Kb n hn (aDt t) q i j) t.val :=
      HasDerivAt.comp_sub_const t.val t.val (by simpa only [sub_self] using hAtZero)
    have hTranslate (r : ℝ) : t.val + (r - t.val) = r := by rw [add_comm, sub_add_cancel]
    simpa only [hTranslate] using hShifted
  refine ⟨hJet, ?_, ?_⟩
  · intro t ht q i
    fin_cases i
    · exact (hJet t ht q 1 2).sub (hJet t ht q 2 1)
    · exact (hJet t ht q 2 0).sub (hJet t ht q 0 2)
    · exact (hJet t ht q 0 1).sub (hJet t ht q 1 0)
  · intro t ht q
    exact (HasDerivAt.fun_sum (fun i _ => hJet t ht q i i)).neg

end KnotHolonomy.ProofExecution20261113.OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives

