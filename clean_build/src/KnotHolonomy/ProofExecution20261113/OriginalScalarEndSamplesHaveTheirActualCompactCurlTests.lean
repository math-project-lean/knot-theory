import KnotHolonomy.ProofExecution20261113.OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

open private spatialRead timeRead
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private chart_inclusion_basis positiveGerm jointRows spaceRows_eq_jet spaceRows
  from KnotHolonomy.ProofExecution20261113.OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives
open private readValue readCurl compact_test_memLp
  from KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
open private mixed_value_sign end_real_time_positive
  from KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
open private modePair pairL2 pairL2_reads
  from KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

universe u

private abbrev Covector (K : Representative) (side : Bool) :=
  (q : EndBase K side) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

private def oneTensor {K : Representative} {side : Bool}
    (a : Covector K side) (q : EndBase K side) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

private def spatialCurl {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (J : Fin 3 → Fin 3 → AxialSlice μ) : Fin 3 → AxialSlice μ :=
  ![J 1 2 - J 2 1, J 2 0 - J 0 2, J 0 1 - J 1 0]

private theorem extract_signed_spatial_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hν : (ν : ℝ) ≠ 0)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let Kb := ASDGeometry.endKnot (K := K) side
    let e := patchedConeFrame Kb (ν : ℝ) 1
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ∃ a : Completion.PositiveTime → Covector K side,
          (∀ t, SmoothTensor ℝ (oneTensor (a t))) ∧
          ∀ (t : ℝ) (ht : 1 < t) (q : EndBase K side),
            let τ : Completion.PositiveTime := ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩
            let z := c (endTimeCylinder K side (t,q))
            let J := fun i j => jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hν)
              (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
              (oneTensor (a τ)) 1 q ![e q i,e q j]
            (∀ i : Fin 3, β z.val ![frame z 0,frame z i.succ] = σ * a τ q (e q i)) ∧
            ∀ j i : Fin 3,
              jetAt ℝ g D (fun w => (β w).toContinuousMultilinearMap) 1 z.val
                ![frame z j.succ,frame z 0,frame z i.succ] = σ * J j i := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D Kb e σ frame hFrame β hβ hSelf
  let Q := EndBase K side
  let T := Completion.PositiveTime
  let I := Completion.ambientEndModel
  let b := fun w : Q × T => (w.1.val,w.2)
  obtain ⟨off,hBoundary,_hSmoothEnd,hdEnd,hProfile⟩ :=
    OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives.the_original_end_cylinder_scalar_jets_have_their_actual_mixed_time_derivatives
      S hG hν side
  obtain ⟨_hRead,a,ha,hSlice,hEval,_hLater⟩ := hProfile β hβ hSelf
  let F := fun w : Q × T => ASDGeometry.endPoint G side (b w) (off w)
  let dF := fun w : Q × T => mfderiv I (𝓡 4) F w
  refine ⟨a,ha,?_⟩
  intro t ht q τ z J
  let p := b (q,τ)
  let y := F (q,τ)
  let Tβ := fun w => (β w).toContinuousMultilinearMap
  obtain ⟨Fchart,_,_,_,_,_,hActual,_,_,hDy,_,_,_,hSmoothRows,_,_,_,_⟩ :=
    OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative.the_original_end_self_dual_pulled_rows_have_their_actual_mixed_time_derivative
      S hG hν β hβ hSelf side p ht (off (q,τ))
  let s := extChartAt (𝓡 3) q
  let E := extChartAt (𝓡 4) y
  let x : Model 4 := WithLp.toLp 2 (Fin.cons τ.val (s q))
  let parameter : Model 4 → UnitS3 × T := fun z =>
    ((s.symm (spatialRead z)).val, positiveGerm τ (timeRead z))
  let coord := E ∘ Fchart ∘ parameter
  let Axis4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let Axis3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let jac (w : Model 4) (r j : Fin 4) := fderiv ℝ coord w (Axis4 j) r
  let B (w : Model 4) (r l : Fin 4) :=
    Tβ (E.symm w) ![chartFrame y w r,chartFrame y w l]
  let C : Model 4 → Fin 3 → ℝ := fun w j =>
    ∑ r : Fin 4, ∑ l : Fin 4, jac w r 0 * jac w l j.succ * B (coord w) r l
  have hxSpace : spatialRead x = s q := by ext j; rfl
  have hxTime : timeRead x = τ.val := rfl
  have hBaseTime : positiveGerm τ (timeRead x) = τ := by
    apply Subtype.ext
    rw [hxTime,positiveGerm,dite_eq_left (show 0 < τ.val from τ.property)]
  have hC : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun w => C w j) x := hSmoothRows
  have hRows :
      ∀ᶠ w in 𝓝 x,
        ∃ hw : ASDGeometry.openEndMap (d := disk) side (parameter w) ∉
            range (Completion.surfaceMap disk),
          ∀ l : Fin 3,
            let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun u => (s.symm u).val)
              (spatialRead w) (Axis3 l)
            C w l = Tβ (ASDGeometry.endPoint G side (parameter w) hw) ![
              ASDGeometry.endVector G side (parameter w) hw (0,1),
              ASDGeometry.endVector G side (parameter w) hw (vy,0)] := hActual
  have hChartNear : ∀ᶠ w in 𝓝 x, spatialRead w ∈ s.target := by
    have hNear := (isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (mem_extChartAt_target q)
    change s.target ∈ 𝓝 (s q) at hNear
    rw [← hxSpace] at hNear
    exact spatialRead.continuous.continuousAt.eventually hNear
  have hJoint : ∀ᶠ w in 𝓝 x, ∀ l : Fin 3, C w l = jointRows q τ a w l := by
    filter_upwards [hRows,hChartNear] with w hw hTarget
    obtain ⟨hw,hActualRow⟩ := hw
    intro l
    let q' := s.symm (spatialRead w)
    let t' := positiveGerm τ (timeRead w)
    let v := chartFrame q (spatialRead w) l
    have hh := hActualRow l
    dsimp only at hh
    rw [chart_inclusion_basis q (spatialRead w) hTarget l] at hh
    change C w l = a t' q' v
    rw [hSlice t' q' v,hdEnd (q',t') (0,1),hdEnd (q',t') (v,0)]
    simpa only [map_zero,Tβ,F,ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using hh
  let old := actualEndMetricFrame S side p (off (q,τ)) 1
  let B₁ := jetAt ℝ g D Tβ 1 y
  have hOldJet (j i : Fin 3) : B₁ ![old j.succ,old 0,old i.succ] = J j i := by
    have hOldRow : B₁ ![old j.succ,old 0,old i.succ] =
        spaceRows Kb ν hν q x C x j i := hDy j i
    have hNative := spaceRows_eq_jet ν hν q τ x x C a hxSpace hxSpace hJoint
      (fun l => (hC l).differentiableAt (by simp)) ha j i
    rw [hBaseTime] at hNative
    exact hOldRow.trans hNative
  let w := endTimeCylinder K side (t,q)
  have hpTime : (⟨w.2.val,end_real_time_positive w.2⟩ : T) = τ := by
    apply Subtype.ext
    change w.2.val = t
    simp only [w,endTimeCylinder,dite_eq_left ht]
  have hPointFrame := hFrame w
  dsimp only at hPointFrame
  change ∃ hp : ASDGeometry.openEndMap (d := disk) side
    (w.1.val,⟨w.2.val,end_real_time_positive w.2⟩) ∉ range (Completion.surfaceMap disk),
      _ at hPointFrame
  rw [hpTime] at hPointFrame
  change ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
    _ at hPointFrame
  obtain ⟨hp,hPoint,hfr⟩ := hPointFrame
  have hp_eq : hp = off (q,τ) := Subsingleton.elim _ _
  subst hp
  have hStock :=
    (OriginalScalarActualSignedEndCodifferential.the_same_actual_signed_end_jet_has_its_stock_codifferential
      S hG side p ht (off (q,τ))).1
  have hAll (j : Fin 4) : (frame z j : Model 4) = (if j = 0 then σ else 1) • old j :=
    (eq_of_heq (hfr j)).trans (hStock j)
  have hSigned : (frame z 0 : Model 4) = σ • old 0 := by
    have h := hAll (0 : Fin 4)
    rw [ite_eq_left (show (0 : Fin 4) = 0 from rfl)] at h
    exact h
  have hSpace (j : Fin 3) : (frame z j.succ : Model 4) = old j.succ := by
    simpa only [ite_eq_right (Fin.succ_ne_zero j),one_smul] using hAll j.succ
  have hTimeRead : dF (q,τ) (0,1) = old 0 := by
    rw [hdEnd]
    change ASDGeometry.endVector G side p (off (q,τ))
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Q → UnitS3) q 0,1) =
        ASDGeometry.endVector G side p (off (q,τ)) (0,1)
    rw [map_zero]
  have hSpaceRead (i : Fin 3) : dF (q,τ) (e q i,0) = old i.succ := by
    rw [hdEnd]
    have hb := hBoundary (q,τ)
    let bEnd := ASDGeometry.endBoundaryPoint G side p (off (q,τ))
    have hb' : bEnd = q := hb
    let spatial (q' : Q) (j : Fin 3) : Model 3 :=
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Q → UnitS3) q' (e q' j)
    have h := hStock i.succ
    change ASDGeometry.endVector G side p (off (q,τ)) (spatial bEnd i,0) =
      (if i.succ = 0 then σ else 1) • old i.succ at h
    rw [hb',ite_eq_right (Fin.succ_ne_zero i),one_smul] at h
    exact h
  have hy : y = z.val := hPoint
  refine ⟨?_,?_⟩
  · intro i
    rw [hSigned,hSpace i,← hy,hEval τ q i]
    change β y ![σ • old 0,old i.succ] =
      σ * β y ![dF (q,τ) (0,1),dF (q,τ) (e q i,0)]
    rw [hTimeRead,hSpaceRead]
    exact mixed_value_sign (β y) σ _ _
  · intro j i
    rw [hSpace j,hSigned,hSpace i,← hy,← hOldJet]
    change B₁ ![old j.succ,σ • old 0,old i.succ] = σ * B₁ ![old j.succ,old 0,old i.succ]
    let L : (TangentSpace (𝓡 4) y) [×3]→L[ℝ] ℝ :=
      FirstCovariantTensor.firstTensor (n := 4) (M := P) (p := 2) ℝ g D Tβ hβ y
    have hL (v : Fin 3 → Model 4) : L v = B₁ v :=
      congrFun (FirstCovariantTensor.firstTensor_full_value (n := 4) (M := P) (p := 2)
        ℝ g D Tβ hβ y) v
    rw [← hL ![old j.succ,σ • old 0,old i.succ],← hL ![old j.succ,old 0,old i.succ]]
    have hUpdate : Function.update (![old j.succ,old 0,old i.succ] : Fin 3 → Model 4) 1
        (σ • old 0) = ![old j.succ,σ • old 0,old i.succ] := by
      funext k
      fin_cases k <;> simp
    have hBase : Function.update (![old j.succ,old 0,old i.succ] : Fin 3 → Model 4) 1
        (old 0) = ![old j.succ,old 0,old i.succ] := Function.update_eq_self 1 _
    simpa only [hUpdate,hBase,smul_eq_mul] using
      L.map_update_smul (![old j.succ,old 0,old i.succ] : Fin 3 → Model 4) 1 σ (old 0)

private theorem componentPairIntegral {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (a b : Fin 3 → Lp ℝ 2 μ) (v w : Q → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ i, ∀ᵐ q ∂μ, a i q = v q i) (hb : ∀ i, ∀ᵐ q ∂μ, b i q = w q i) :
    (∑ i, inner ℝ (a i) (b i)) = ∫ q, inner ℝ (v q) (w q) ∂μ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum Finset.univ (fun i _ => L2.integrable_inner (a i) (b i))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hb] with q haq hbq
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [haq i,hbq i]

private theorem strongPairGreen {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {U V : ℕ → Fin 3 → AxialSlice μ} {u v : Fin 3 → AxialSlice μ}
    (hU : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hV : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (v i)))
    (b₀ b₁ : Fin 3 → Lp ℝ 2 μ)
    (hGreen : ∀ n, ∀ᵐ t ∂Axial, modePair (V n) b₀ t = modePair (U n) b₁ t) :
    ∀ᵐ t ∂Axial, modePair v b₀ t = modePair u b₁ t := by
  have hEq (n : ℕ) : pairL2 b₀ (V n) = pairL2 b₁ (U n) := by
    have hh : modePair (V n) b₀ =ᵐ[Axial] modePair (U n) b₁ := hGreen n
    exact Lp.ext ((pairL2_reads (V n) b₀).trans (hh.trans (pairL2_reads (U n) b₁).symm))
  have hv := ((pairL2 b₀).continuous.tendsto v).comp (tendsto_pi_nhds.mpr hV)
  have hu := ((pairL2 b₁).continuous.tendsto u).comp (tendsto_pi_nhds.mpr hU)
  have he : pairL2 b₀ v = pairL2 b₁ u := tendsto_nhds_unique hv
    (by simpa only [Function.comp_def,hEq] using hu)
  have hRead := (pairL2_reads v b₀).symm
  rw [he] at hRead
  exact hRead.trans (pairL2_reads u b₁)

/-- Actual spatial integration by parts on the smooth samples, and on the
same strong end rows. No closed 3D graph membership or bound on first jets
is imposed on the 4D weak limit or its smooth samples. -/
theorem the_same_signed_end_samples_and_limits_have_their_actual_compact_curl_green :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let Kb := ASDGeometry.endKnot (K := K) side
    let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG.metric.1)
    let μ := endBaseVolume K ν side
    let Slice := AxialSlice μ
    let curlRows := fun (r : Fin 3 → Fin 3 → Slice) =>
      (![r 1 2 - r 2 1, r 2 0 - r 0 2, r 0 1 - r 1 0] : Fin 3 → Slice)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (β : ℕ → (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ n, SmoothTensor ℝ (fun q => (β n q).toContinuousMultilinearMap)) →
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        ∀ (U : ℕ → Fin 3 → Slice) (J : ℕ → Fin 3 → Fin 3 → Slice)
          (u v : Fin 3 → Slice),
          let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
          (∀ n i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            U n i t q = β n (z (t,q)).val ![frame (z (t,q)) 0,frame (z (t,q)) i.succ]) →
          (∀ n j i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            J n j i t q = jetAt ℝ g D (fun w => (β n w).toContinuousMultilinearMap)
              1 (z (t,q)).val ![frame (z (t,q)) j.succ,frame (z (t,q)) 0,frame (z (t,q)) i.succ]) →
          (∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i))) →
          (∀ i, Tendsto (fun n => curlRows (J n) i) atTop (𝓝 (v i))) →
          ∀ (b : (q : EndBase K side) → TangentSpace (𝓡 3) q →L[ℝ] ℝ), SmoothTensor ℝ (fun q =>
            ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (b q)) →
            (∀ i : Fin 3, HasCompactSupport (fun q => readValue Kb ν b q i)) →
            ∃ b₀ b₁ : Fin 3 → Lp ℝ 2 μ,
              (∀ i, ∀ᵐ q ∂μ, b₀ i q = readValue Kb ν b q i) ∧
              (∀ i, ∀ᵐ q ∂μ, b₁ i q = readCurl Kb ν hn b q i) ∧
              (∀ n, ∀ᵐ t ∂Axial,
                modePair (curlRows (J n)) b₀ t = modePair (U n) b₁ t) ∧
              (∀ᵐ t ∂Axial, modePair v b₀ t = modePair u b₁ t) ∧
              ((∀ q, readCurl Kb ν hn b q = 0) →
                ∀ᵐ t ∂Axial, modePair v b₀ t = 0) := by
  classical
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D Kb hn μ Slice curlRows frame hFrame β hβ hSelf U J u v z hU hJ hUlim hVlim b hb hComp
  have hν : 0 < ν := hG.metric.1
  obtain ⟨hb0,hb1⟩ := compact_test_memLp Kb ν hν hn b hb hComp
  let pr (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ i
  let B₀ (i : Fin 3) := (pr i).compLpL 2 μ (hb0.toLp _)
  let B₁ (i : Fin 3) := (pr i).compLpL 2 μ (hb1.toLp _)
  have hB₀ (i : Fin 3) : ∀ᵐ q ∂μ, B₀ i q = readValue Kb ν b q i := by
    filter_upwards [(pr i).coeFn_compLpL (hb0.toLp _),hb0.coeFn_toLp] with q he hq
    exact he.trans (congrArg (pr i) hq)
  have hB₁ (i : Fin 3) : ∀ᵐ q ∂μ, B₁ i q = readCurl Kb ν hn b q i := by
    filter_upwards [(pr i).coeFn_compLpL (hb1.toLp _),hb1.coeFn_toLp] with q he hq
    exact he.trans (congrArg (pr i) hq)
  have hGT (n : ℕ) : ∀ᵐ t ∂Axial,
      modePair (spatialCurl (J n)) B₀ t = modePair (U n) B₁ t := by
    obtain ⟨a,ha,haRows⟩ := extract_signed_spatial_rows S hG hn side c
      frame hFrame (β n) (hβ n) (hSelf n)
    let σ := ASDGeometry.endTimeSign side
    have hJAll (j : Fin 3) : ∀ᵐ t ∂Axial, ∀ i : Fin 3, ∀ᵐ q ∂μ,
        J n j i t q = jetAt ℝ g D (fun w => (β n w).toContinuousMultilinearMap)
          1 (z (t,q)).val ![frame (z (t,q)) j.succ,frame (z (t,q)) 0,frame (z (t,q)) i.succ] :=
      ae_all_iff.mpr (hJ n j)
    have hSubOne (j i l k : Fin 3) : ∀ᵐ t ∂Axial,
        (J n j i - J n l k) t = J n j i t - J n l k t :=
      Lp.coeFn_sub _ _
    have hSubAll : ∀ᵐ t ∂Axial, ∀ j i l k : Fin 3,
        (J n j i - J n l k) t = J n j i t - J n l k t :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
        ae_all_iff.mpr fun l => ae_all_iff.mpr (hSubOne j i l)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1 : ℝ))),
      ae_all_iff.mpr (hU n),ae_all_iff.mpr hJAll,hSubAll] with t ht hU₀ hJ₀ hSubT
    let τ : Completion.PositiveTime := ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩
    have hU₁ (i : Fin 3) : ∀ᵐ q ∂μ, U n i t q =
        (σ • readValue Kb ν (a τ) q) i :=
      (hU₀ i).mono fun q hq => hq.trans ((haRows t ht q).1 i)
    have hJ₁ (j i : Fin 3) : ∀ᵐ q ∂μ, J n j i t q =
        σ * jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hn)
          (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
          (oneTensor (a τ)) 1 q ![patchedConeFrame Kb (ν : ℝ) 1 q j,
            patchedConeFrame Kb (ν : ℝ) 1 q i] :=
      (hJ₀ j i).mono fun q hq => hq.trans ((haRows t ht q).2 j i)
    let N (q : EndBase K side) (j i : Fin 3) :=
      jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hn)
        (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
        (oneTensor (a τ)) 1 q ![patchedConeFrame Kb (ν : ℝ) 1 q j,
          patchedConeFrame Kb (ν : ℝ) 1 q i]
    have hSub (j i l k : Fin 3) : ∀ᵐ q ∂μ, (J n j i - J n l k) t q =
        σ * (N q j i - N q l k) := by
      rw [hSubT j i l k]
      filter_upwards [Lp.coeFn_sub (J n j i t) (J n l k t),hJ₁ j i,hJ₁ l k] with q hq ha hb
      change J n j i t q = σ * N q j i at ha
      change J n l k t q = σ * N q l k at hb
      change (J n j i t - J n l k t) q = J n j i t q - J n l k t q at hq
      rw [hq,ha,hb,mul_sub]
    have hCurl (i : Fin 3) : ∀ᵐ q ∂μ, spatialCurl (J n) i t q =
        (σ • readCurl Kb ν hn (a τ) q) i := by
      fin_cases i
      · exact hSub 1 2 2 1
      · exact hSub 2 0 0 2
      · exact hSub 0 1 1 0
    have hGreen₀ :=
      OriginalEndScalarCurlHasItsActualSymmetricGreenPairing.the_original_end_scalar_curl_has_its_actual_symmetric_green_pairing
        Kb ν hν hn b (a τ) hb (ha τ) hComp
    have hGreen :
        (∫ q, inner ℝ (readValue Kb ν b q) (readCurl Kb ν hn (a τ) q) ∂μ) =
          (∫ q, inner ℝ (readValue Kb ν (a τ) q) (readCurl Kb ν hn b q) ∂μ) := hGreen₀.2.2
    change (∑ i, inner ℝ (spatialCurl (J n) i t) (B₀ i)) =
      ∑ i, inner ℝ (U n i t) (B₁ i)
    rw [componentPairIntegral _ _ _ _ hCurl hB₀,componentPairIntegral _ _ _ _ hU₁ hB₁]
    simp only [real_inner_smul_left,integral_const_mul]

    have hComm :
        (∫ q, inner ℝ (readCurl Kb ν hn (a τ) q) (readValue Kb ν b q) ∂μ) =
          (∫ q, inner ℝ (readValue Kb ν b q) (readCurl Kb ν hn (a τ) q) ∂μ) :=
      integral_congr_ae (Eventually.of_forall fun q => real_inner_comm _ _)
    rw [hComm,hGreen]
  have hGlim := strongPairGreen hUlim hVlim B₀ B₁ hGT
  refine ⟨B₀,B₁,hB₀,hB₁,hGT,hGlim,?_⟩
  intro hz
  have hz₁ (i : Fin 3) : B₁ i = 0 := by
    apply Lp.ext

    have hZ : (⇑(B₁ i)) =ᵐ[μ] (0 : EndBase K side → ℝ) :=
      (hB₁ i).mono fun q hq => hq.trans (congrArg (pr i) (hz q))
    have hZeroRead : (⇑(0 : Lp ℝ 2 μ)) =ᵐ[μ] (0 : EndBase K side → ℝ) := Lp.coeFn_zero _ _ _
    exact hZ.trans hZeroRead.symm
  exact hGlim.mono fun t ht => by simpa only [modePair,hz₁,inner_zero_right,Finset.sum_const_zero] using ht

end KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests
