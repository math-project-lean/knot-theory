import KnotHolonomy.ProofExecution20261113.S4OriginalNativeSU2HasFiniteIsometricEmbedding
import KnotHolonomy.ProofExecution20261113.OriginalProjectedTwoPlaneHasSmoothAdaptedFrames
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped BigOperators Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Model := ASDSectors.SU2Model
private abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B803:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f0fe6473d766_B803_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def physicalChart (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem physicalChart_target (c : Bool) : (physicalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem physicalChart_inverse (c : Bool) (x : E4) :
    (physicalChart c).symm x = S4StereographicMetric.sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem physicalChart_left_read (c : Bool) (x : E4) :
    physicalChart c (S4StereographicMetric.sphereMap c x) = x := by
  rw [← physicalChart_inverse c x]
  exact (physicalChart c).right_inv (by rw [physicalChart_target]; exact Set.mem_univ _)

private theorem physicalChart_on_source (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (physicalChart c) (physicalChart c).source := by
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

private theorem sphereMap_image_open (c : Bool) {U : Set E4} (hU : IsOpen U) :
    IsOpen (S4StereographicMetric.sphereMap c '' U) := by
  rw [← show (physicalChart c).symm = S4StereographicMetric.sphereMap c from funext (physicalChart_inverse c)]
  apply (physicalChart c).isOpen_image_symm_of_subset_target hU
  rw [physicalChart_target]
  exact Set.subset_univ _

private theorem sphereMap_mem_physical_source (c : Bool) (x : E4) :
    S4StereographicMetric.sphereMap c x ∈ (physicalChart c).source := by
  rw [← physicalChart_inverse c x]
  exact (physicalChart c).mapsTo_symm (by rw [physicalChart_target]; exact Set.mem_univ _)

run_cmd recordBoundary "THE_ACTUAL_TWO_STEREOGRAPHIC_INVERSES"

private theorem smooth_complex_composition (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Model →L[ℂ] Ambient n) × (Ambient n →L[ℂ] Model) =>
      p.1.comp p.2) := by
  let B : (Model →L[ℂ] Ambient n) →L[ℝ] (Ambient n →L[ℂ] Model) →L[ℝ] (Ambient n →L[ℂ] Ambient n) :=
    (ContinuousLinearMap.compL ℂ (Ambient n) Model (Ambient n)).bilinearRestrictScalars ℝ
  exact B.isBoundedBilinearMap.contDiff

private theorem smooth_complex_evaluation (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Ambient n →L[ℂ] Model) × Ambient n => p.1 p.2) := by
  let B : (Ambient n →L[ℂ] Model) →L[ℝ] Ambient n →L[ℝ] Model :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℂ Model :
      Ambient n →L[ℂ] (Ambient n →L[ℂ] Model) →L[ℂ] Model)).bilinearRestrictScalars ℝ
  exact B.isBoundedBilinearMap.contDiff

private theorem same_projection_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (J : (p : Sphere) → E.Fiber p →L[ℂ] Ambient n)
    (R : (p : Sphere) → Ambient n →L[ℂ] E.Fiber p)
    (hRead : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Model →L[ℂ] Ambient n) ∞
        (fun p => (J p).comp (t.symmL ℂ p)) t.baseSet ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Model) ∞
        (fun p => (t.continuousLinearMapAt ℂ p).comp (R p)) t.baseSet) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Ambient n) ∞ (fun p => (J p).comp (R p)) := by
  intro p
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hp : p ∈ t.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Model E.Fiber p
  have hJ := ((hRead p).1 p hp).contMDiffAt (t.open_baseSet.mem_nhds hp)
  have hR := ((hRead p).2 p hp).contMDiffAt (t.open_baseSet.mem_nhds hp)
  have hComp := (smooth_complex_composition n).comp_contMDiffAt (hJ.prodMk_space hR)
  apply hComp.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hp] with z hz
  apply ContinuousLinearMap.ext
  intro w
  change J z (R z w) =
    J z (t.symmL ℂ z (t.continuousLinearMapAt ℂ z (R z w)))
  rw [t.symmL_continuousLinearMapAt (R := ℂ) hz]

private theorem same_native_readback_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (R : (p : Sphere) → Ambient n →L[ℂ] E.Fiber p)
    (hRead : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Model) ∞
        (fun p => (t.continuousLinearMapAt ℂ p).comp (R p)) t.baseSet)
    {V : Set Sphere} (hV : IsOpen V) {f : Sphere → Ambient n}
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n) ∞ f V) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun p => Bundle.TotalSpace.mk' Model p (R p (f p))) V := by
  intro p hp
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hpT : p ∈ t.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Model E.Fiber p
  have hR := (hRead p p hpT).contMDiffAt (t.open_baseSet.mem_nhds hpT)
  have hfAt := (hf p hp).contMDiffAt (hV.mem_nhds hp)
  have hEval := (smooth_complex_evaluation n).comp_contMDiffAt (hR.prodMk_space hfAt)
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.contMDiffAt_section_iff hpT).mpr
  apply hEval.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hpT] with q hq
  exact (t.continuousLinearMapAt_apply_of_mem ℂ hq (R q (f q))).symm

private theorem same_projection_rank_two (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (p : Sphere) (J : E.Fiber p →L[ℂ] Ambient n) (R : Ambient n →L[ℂ] E.Fiber p)
    (hLeft : ∀ v, R (J v) = v) :
    Module.finrank ℂ (LinearMap.range (J.comp R).toLinearMap) = 2 := by
  have hRange : LinearMap.range (J.comp R).toLinearMap = LinearMap.range J.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact ⟨R w,rfl⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨J v,?_⟩
      change J (R (J v)) = J v
      rw [hLeft]
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt Model E.Fiber p
  have hJ : Function.Injective J := Function.LeftInverse.injective hLeft
  calc
    _ = Module.finrank ℂ (LinearMap.range J.toLinearMap) :=
      congrArg (fun V : Submodule ℂ (Ambient n) => Module.finrank ℂ V) hRange
    _ = Module.finrank ℂ (E.Fiber p) := (LinearEquiv.ofInjective J.toLinearMap hJ).finrank_eq.symm
    _ = Module.finrank ℂ Model := (t.linearEquivAt ℂ p hp).finrank_eq
    _ = 2 := finrank_euclideanSpace_fin

run_cmd recordBoundary "SAME_J_R_PROJECTION_SMOOTH_RANK_TWO_AND_NATIVE_READBACK"

set_option linter.unusedTactic false in
theorem the_original_native_su2_has_the_same_frames_on_its_physical_four_balls :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
  let S := S4StereographicMetric.S4;
  ∃ n : ℕ,
    let F := EuclideanSpace ℂ (Fin n);
    ∃ (J : (q : S) → E.Fiber q →L[ℂ] F)
      (R : (q : S) → F →L[ℂ] E.Fiber q),
      (∀ (q : S) (v : E.Fiber q) (w : F),
        inner ℂ (J q v) w = inner ℂ v (R q w)) ∧
      (∀ (q : S) (v : E.Fiber q), R q (J q v) = v) ∧
      (∀ a : S,
        let e := S4LocalTwistedCharts.fundamentalChart E a;
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
          (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
          (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) ∧
      ∀ c : Bool,
        let X := S4StereographicMetric.E4;
        let q := S4StereographicMetric.sphereMap c;
        let D := Metric.closedBall (0 : X) 1;
        let U := Metric.ball (0 : X) 2;
        let V := q '' U;
        let P := fun x : X => (J (q x)).comp (R (q x));
        IsOpen V ∧ q '' D ⊆ V ∧ ContDiff ℝ ∞ P ∧
        ∃ (e : Fin 2 → X → F) (s : Fin 2 → (p : S) → E.Fiber p),
          (∀ i : Fin 2, ContDiffOn ℝ ∞ (e i) U ∧
            ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s i p)) V) ∧
          (∀ x ∈ U, Orthonormal ℂ (fun i : Fin 2 => e i x) ∧
            (∀ i : Fin 2, P x (e i x) = e i x ∧
              s i (q x) = R (q x) (e i x)) ∧
            ∀ z : F, P x z = ∑ i : Fin 2, inner ℂ (e i x) z • e i x) ∧
          ∀ p ∈ V, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
            ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z := by
  intro E S
  obtain ⟨n,J,R,hAdj,hLeft,hRead⟩ :=
    S4OriginalNativeSU2HasFiniteIsometricEmbedding.the_original_native_su2_has_its_smooth_finite_isometric_embedding E
  refine ⟨n,J,R,hAdj,hLeft,hRead,?_⟩
  intro c X q D U V P
  let F := Ambient n
  have hV : IsOpen V := sphereMap_image_open c Metric.isOpen_ball
  have hDU : D ⊆ U := Metric.closedBall_subset_ball (by norm_num)
  have hP : ContDiff ℝ ∞ P :=
    ((same_projection_smooth E n J R hRead).comp (S4StereographicMetric.sphereMap_smooth c ∞)).contDiff
  have hIdem (x : X) : (P x).comp (P x) = P x := by
    apply ContinuousLinearMap.ext
    intro w
    change J (q x) (R (q x) (J (q x) (R (q x) w))) = J (q x) (R (q x) w)
    rw [hLeft]
  have hHermitian (x : X) (v w : F) : inner ℂ (P x v) w = inner ℂ v (P x w) := calc
    _ = inner ℂ (R (q x) v) (R (q x) w) := hAdj (q x) (R (q x) v) w
    _ = (starRingEnd ℂ) (inner ℂ (R (q x) w) (R (q x) v)) := (inner_conj_symm _ _).symm
    _ = _ := by
      rw [← hAdj (q x) (R (q x) w) v]
      exact inner_conj_symm v (P x w)
  have hRank (x : X) : Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = 2 :=
    same_projection_rank_two E n (q x) (J (q x)) (R (q x)) (hLeft (q x))
  obtain ⟨u,v,hu,hv,hFrame⟩ :=
    OriginalProjectedTwoPlaneHasSmoothAdaptedFrames.same_projected_two_plane_has_its_smooth_frame
      4 n 1 3 (by norm_num) (by norm_num) P
      ⟨hP.contDiffOn,fun x _ => ⟨hIdem x,hHermitian x⟩⟩ (fun x _ => hRank x)
  have hRadius : ((1 + 3) / 2 : ℝ) = 2 := by norm_num
  rw [hRadius] at hu hv hFrame
  let e : Fin 2 → X → F := fun i x => (![u x,v x] : Fin 2 → F) i
  let s : Fin 2 → (p : S) → E.Fiber p := fun i p => R p (e i (physicalChart c p))
  have he (i : Fin 2) : ContDiffOn ℝ ∞ (e i) U := by
    fin_cases i
    · exact hu
    · exact hv
  have hVsource : V ⊆ (physicalChart c).source := by
    rintro _ ⟨x,_,rfl⟩
    exact sphereMap_mem_physical_source c x
  have hInvMaps : Set.MapsTo (physicalChart c) V U := by
    rintro _ ⟨x,hx,rfl⟩
    show physicalChart c (q x) ∈ U
    rw [show physicalChart c (q x) = x from physicalChart_left_read c x]
    exact hx
  have hs (i : Fin 2) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
        (fun p => Bundle.TotalSpace.mk' Model p (s i p)) V :=
    same_native_readback_smooth E n R (fun a => (hRead a).2) hV
      ((he i).contMDiffOn.comp ((physicalChart_on_source c).mono hVsource) hInvMaps)
  run_tac do liftM (recordBoundary "B799_FRAME_AND_NATIVE_SECTIONS_ON_BOTH_ACTUAL_CHARTS")
  have hSRead (i : Fin 2) (x : X) : s i (q x) = R (q x) (e i x) := by
    dsimp only [s]
    rw [show physicalChart c (q x) = x from physicalChart_left_read c x]
  have hFix (x : X) (hx : x ∈ U) (i : Fin 2) : P x (e i x) = e i x := by
    fin_cases i
    · exact (hFrame x hx).2.1
    · exact (hFrame x hx).2.2.1
  have hSum (x : X) (hx : x ∈ U) (z : F) :
      P x z = ∑ i : Fin 2, inner ℂ (e i x) z • e i x := by
    simpa [Fin.sum_univ_two,e] using (hFrame x hx).2.2.2 z
  refine ⟨hV,Set.image_mono hDU,hP,e,s,fun i => ⟨he i,hs i⟩,?_,?_⟩
  · exact fun x hx => ⟨(hFrame x hx).1,fun i => ⟨hFix x hx i,hSRead i x⟩,hSum x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hInner (a b : E.Fiber (q x)) :
        inner ℂ (J (q x) a) (J (q x) b) = inner ℂ a b :=
      (hAdj (q x) a (J (q x) b)).trans (by rw [hLeft])
    have hJE (i : Fin 2) : J (q x) (s i (q x)) = e i x := by
      rw [hSRead]
      exact hFix x hx i
    refine ⟨?_,?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      rw [← hInner, hJE i, hJE j]
      exact (orthonormal_iff_ite.mp (hFrame x hx).1) i j
    · intro z
      apply (Function.LeftInverse.injective (hLeft (q x)) : Function.Injective (J (q x)))
      have hCoeff (i : Fin 2) :
          inner ℂ (s i (q x)) z = inner ℂ (e i x) (J (q x) z) := by rw [← hInner, hJE]
      calc
        _ = ∑ i : Fin 2, inner ℂ (e i x) (J (q x) z) • e i x := by
          simp only [map_sum,map_smul,hCoeff,hJE]
        _ = P x (J (q x) z) := (hSum x hx (J (q x) z)).symm
        _ = _ := by
          change J (q x) (R (q x) (J (q x) z)) = J (q x) z
          rw [hLeft]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls
