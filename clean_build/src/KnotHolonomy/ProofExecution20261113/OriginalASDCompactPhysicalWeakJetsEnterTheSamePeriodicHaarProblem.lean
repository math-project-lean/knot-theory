import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalWeakJetsEnterTheSamePeriodicHaarProblem

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1176:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f68bb70afd1d_B1176_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i 1
private abbrev part {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : E4 → F) (x : E4) : F := fderiv ℝ v x (dir i)

private theorem part_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E4 → F} (h : ContDiff ℝ ∞ v) (i : Fin 4) : ContDiff ℝ ∞ (part i v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem part_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v w : E4 → F} {x : E4} (h : v =ᶠ[𝓝 x] w) (i : Fin 4) :
    part i v =ᶠ[𝓝 x] part i w := h.fderiv.fun_comp (fun L => L (dir i))

private abbrev starFirst {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (j : Fin 4) (x : E4) : EndColor r :=
  ((∑ i : Fin 4, (part i (a i j) x + part i (a j i) x)) • ContinuousLinearMap.id ℝ (Color r)) -
    (b j x).adjoint

private abbrev starZero {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r) (x : E4) : EndColor r :=
  ((∑ i : Fin 4, ∑ j : Fin 4, part i (part j (a i j)) x) • ContinuousLinearMap.id ℝ (Color r)) -
    (∑ i : Fin 4, (part i (b i) x).adjoint) + (c x).adjoint

private abbrev starOperator {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r) (v : E4 → Color r) (x : E4) : Color r :=
  -(∑ i : Fin 4, part i (part i v) x) +
    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • part i (part j v) x) +
    (∑ i : Fin 4, starFirst a b i x (part i v x)) + starZero a b c x (v x)

private theorem adjoint_smooth {r : ℕ} {L : E4 → EndColor r} (h : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun x => (L x).adjoint) := by
  let A : EndColor r →L[ℝ] EndColor r :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  exact A.contDiff.comp h

private theorem star_smooth {r : ℕ} {a : Fin 4 → Fin 4 → E4 → ℝ}
    {b : Fin 4 → E4 → EndColor r} {c : E4 → EndColor r}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ContDiff ℝ ∞ c)
    {v : E4 → Color r} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (starOperator a b c v) := by
  have hB (j : Fin 4) : ContDiff ℝ ∞ (starFirst a b j) :=
    ((ContDiff.sum fun i _ => (part_smooth (ha i j) i).add (part_smooth (ha j i) i)).smul_const _).sub
      (adjoint_smooth (hb j))
  have hC : ContDiff ℝ ∞ (starZero a b c) :=
    (((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      part_smooth (part_smooth (ha i j) j) i).smul_const _).sub
        (ContDiff.sum fun i _ => adjoint_smooth (part_smooth (hb i) i))).add (adjoint_smooth hc)
  have h1 (i : Fin 4) := part_smooth hv i
  have h2 (i j : Fin 4) := part_smooth (h1 j) i
  have hLap : ContDiff ℝ ∞ (fun x : E4 => ∑ i : Fin 4, part i (part i v) x) :=
    ContDiff.sum fun i _ => h2 i i
  have hPrincipal : ContDiff ℝ ∞ (fun x : E4 => ∑ i : Fin 4, ∑ j : Fin 4,
      a i j x • part i (part j v) x) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (ha i j).smul (h2 i j)
  have hLower : ContDiff ℝ ∞ (fun x : E4 => ∑ i : Fin 4, starFirst a b i x (part i v x)) :=
    ContDiff.sum fun i _ => (hB i).clm_apply (h1 i)
  exact ((hLap.neg.add hPrincipal).add hLower).add (hC.clm_apply hv)

private theorem star_germ {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r)
    {v w : E4 → Color r} {x : E4} (h : v =ᶠ[𝓝 x] w) :
    starOperator a b c v x = starOperator a b c w x := by
  have h0 : v x = w x := h.eq_of_nhds
  have h1 (i : Fin 4) : part i v x = part i w x := (part_germ h i).eq_of_nhds
  have h2 (i j : Fin 4) : part i (part j v) x = part i (part j w) x :=
    (part_germ (part_germ h j) i).eq_of_nhds
  simp only [starOperator, h0, h1, h2]

private theorem vanishes_germ {r : ℕ} {U : Set E4} {v : E4 → Color r}
    (h : tsupport v ⊆ U) {x : E4} (hx : x ∉ U) : v =ᶠ[𝓝 x] 0 := by
  have hn : x ∉ tsupport v := fun h' => hx (h h')
  filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hn] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

private theorem first_vanishes {r : ℕ} {U : Set E4} {v : E4 → Color r}
    (h : tsupport v ⊆ U) {x : E4} (hx : x ∉ U) (i : Fin 4) : part i v x = 0 := by
  have he := (part_germ (vanishes_germ h hx) i).eq_of_nhds
  simpa only [part, fderiv_zero, Pi.zero_apply, zero_apply] using he

private theorem star_vanishes {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (b : Fin 4 → E4 → EndColor r) (c : E4 → EndColor r)
    {U : Set E4} {v : E4 → Color r} (h : tsupport v ⊆ U) {x : E4} (hx : x ∉ U) :
    starOperator a b c v x = 0 := by
  rw [star_germ a b c (vanishes_germ h hx)]
  have hPartZero (i : Fin 4) : part i (0 : E4 → Color r) = 0 := by
    funext y
    simp only [part, fderiv_zero, Pi.zero_apply, zero_apply]
  simp [starOperator, hPartZero]

private theorem compact_l2 {r : ℕ} {K : Set E4} (hK : IsCompact K)
    {p : E4 → Color r} (hp : Continuous p) : MemLp p 2 ((volume : Measure E4).restrict K) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  apply (memLp_const B).mono' hp.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hB x hx

run_cmd recordBoundary "SAME_FIRST_AND_SECOND_GERMS_AND_COMPACT_PHYSICAL_L2"

set_option linter.unusedTactic false in
theorem compact_physical_Pstar_and_first_weak_jets_transfer_to_same_periodic_Haar :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let mu := (volume : Measure A);
  let H := Lp C 2 mu;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let EndC := C →L[ℝ] C;
  let I := ContinuousLinearMap.id ℝ C;
  let delta := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : E → F) x => fderiv ℝ v x (dir i);
  ∀ (K : Set E), IsCompact K → K ⊆ openBox →
    let muK := (volume : Measure E).restrict K;
    let HK := Lp C 2 muK;
    let Ktor := physRead ⁻¹' K;
    ∃ ret : HK →L[ℝ] H,
      (∀ f : HK, (fun z : A => ret f z) =ᵐ[mu]
        Ktor.indicator (fun z => f (physRead z))) ∧
      ∀ (U : Set E), IsOpen U → U ⊆ K →
        let phys := (volume : Measure E).restrict U;
        let W : Set E := {x | ∃ n : Fin 4 → ℤ, x+lattice n ∈ U};
        let Test := fun (v : E → C) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
        let TorTest := fun (v : E → C) => ContDiff ℝ ∞ v ∧
          (∀ (n : Fin 4 → ℤ) x, v (x+lattice n)=v x) ∧ tsupport v ⊆ W;
        ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC),
          (∀ i j, ContDiff ℝ ∞ (a i j)) →
          (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
          let bstar := fun (j : Fin 4) (x : E) =>
            ((∑ i : Fin 4, (delta i (a i j) x + delta i (a j i) x)) • I) - (b j x).adjoint;
          let cstar := fun x =>
            ((∑ i : Fin 4, ∑ j : Fin 4, delta i (delta j (a i j)) x) • I) -
              (∑ i : Fin 4, (delta i (b i) x).adjoint) + (c x).adjoint;
          let Ps := fun (v : E → C) (x : E) =>
            -(∑ i : Fin 4, delta i (delta i v) x) +
              (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j v) x) +
              (∑ i : Fin 4, bstar i x (delta i v x)) + cstar x (v x);
          ∀ (u g : HK) (du : Fin 4 → HK),
            (∀ v, Test v →
              (∫ x : E, inner ℝ (u x) (Ps v x) ∂phys) =
                ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
            (∀ i v, Test v →
              (∫ x : E, inner ℝ (du i x) (v x) ∂phys) =
                -(∫ x : E, inner ℝ (u x) (delta i v x) ∂phys)) →
            (∀ v, TorTest v →
              (∫ z : A, inner ℝ (ret u z) (Ps v (physRead z)) ∂mu) =
                ∫ z : A, inner ℝ (ret g z) (v (physRead z)) ∂mu) ∧
            ∀ i v, TorTest v →
              (∫ z : A, inner ℝ (ret (du i) z) (v (physRead z)) ∂mu) =
                -(∫ z : A, inner ℝ (ret u z) (delta i v (physRead z)) ∂mu)

:= by
  classical
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro K hK hKbox
  let C := Color r
  let A := UnitAddTorus (Fin 4)
  let mu := (volume : Measure A)
  let m0 : ℝ := ((2 * Real.pi)^4)⁻¹
  let physRead (z : A) : E4 := WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let muK := (volume : Measure E4).restrict K
  let HK := Lp C 2 muK
  let Ktor := physRead ⁻¹' K
  let halfOpenBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}
  let lattice (n : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))
  let idE : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.refl ℝ E4
  have hDet : LinearMap.det idE.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) = 1
    exact LinearMap.det_id
  have hPos : 0 < |LinearMap.det idE.toLinearEquiv.toLinearMap| := by rw [hDet, abs_one]; exact zero_lt_one
  have hAffine : (fun x : E4 => 0 + idE x) = id := by
    funext x
    exact zero_add x
  have hAffineVolume : Measure.map (fun x : E4 => 0 + idE x) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det idE.toLinearEquiv.toLinearMap|⁻¹) • volume := by
    rw [hAffine, Measure.map_id, hDet, abs_one, inv_one, ENNReal.ofReal_one, one_smul]
  have hM0 : ((2 * Real.pi)^4)⁻¹ * |LinearMap.det idE.toLinearEquiv.toLinearMap|⁻¹ = m0 := by
    rw [hDet, abs_one, inv_one, mul_one]
  have hKhalf : K ⊆ (fun x : E4 => 0 + idE x) '' halfOpenBox := by
    intro x hx
    refine ⟨x, fun i => ⟨(hKbox hx i).1, (hKbox hx i).2.le⟩, congrFun hAffine x⟩
  have hReturn :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      C (0 : E4) idE hPos hAffineVolume K hK hKhalf
  simp only [hAffine, id_comp, hM0] at hReturn
  obtain ⟨hEmb, hMap, _, _, _, ret, _, hRet, _, _, _, _, _, _, hPair⟩ := hReturn
  have hChart : MeasurableEmbedding physRead := hEmb
  have hRetRead (f : HK) : (fun z : A => ret f z) =ᵐ[mu]
      Ktor.indicator (fun z => f (physRead z)) :=
    hRet f
  have hKtor : MeasurableSet Ktor := hChart.measurable hK.isClosed.measurableSet
  have hPush : Measure.map physRead (mu.restrict Ktor) = ENNReal.ofReal m0 • muK := hMap.map_eq
  have hMass : 0 < m0 := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)
  have hMassNE : ENNReal.ofReal m0 ≠ 0 := (ENNReal.ofReal_pos.mpr hMass).ne'
  run_tac liftM (recordBoundary "SAME_B1174_RETURN_AT_ACTUAL_IDENTITY_AFFINE_CHART")
  refine ⟨ret, hRetRead, ?_⟩
  intro U hU hUK
  let phys := (volume : Measure E4).restrict U
  let W : Set E4 := {x | ∃ n : Fin 4 → ℤ, x + lattice n ∈ U}
  let Test (v : E4 → C) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U
  let TorTest (v : E4 → C) := ContDiff ℝ ∞ v ∧
    (∀ (n : Fin 4 → ℤ) x, v (x + lattice n) = v x) ∧ tsupport v ⊆ W
  intro a b c ha hb hc u g du hP hD
  let Ps := starOperator a b c
  obtain ⟨_, _, hCell, _, hBackward⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      C U hU (hUK.trans hKbox)
  have hPrepare (v : E4 → C) (hv : TorTest v) :
      ∃ p : E4 → C, Test p ∧
        (∀ z : A, p (physRead z) = v (physRead z)) ∧
        (∀ i (z : A), part i p (physRead z) = part i v (physRead z)) ∧
        ∀ z : A, Ps p (physRead z) = Ps v (physRead z) := by
    obtain ⟨p, hp, hpK, hpU, O, hO, hBox, hGerm⟩ := hBackward v hv.1 hv.2.1 hv.2.2
    have hG (z : A) : p =ᶠ[𝓝 (physRead z)] v :=
      hGerm.eventuallyEq_of_mem (hO.mem_nhds (hBox (hCell z)))
    exact ⟨p, ⟨hp, hpK, hpU⟩, (fun z => (hG z).eq_of_nhds),
      (fun i z => (part_germ (hG z) i).eq_of_nhds),
      (fun z => star_germ a b c (hG z))⟩
  have hTransport (f : HK) (p t : E4 → C) (hp : Continuous p)
      (hp0 : ∀ x ∉ U, p x = 0) (hAgree : ∀ z : A, p (physRead z) = t (physRead z)) :
      (∫ z : A, inner ℝ (ret f z) (t (physRead z)) ∂mu) =
        m0 * ∫ x : E4, inner ℝ (f x) (p x) ∂phys := by
    have hLp : MemLp p 2 muK := compact_l2 hK hp
    let Pk := hLp.toLp p
    have hPk : (fun x : E4 => Pk x) =ᵐ[muK] p := hLp.coeFn_toLp
    have haMap : ∀ᵐ x ∂Measure.map physRead (mu.restrict Ktor), Pk x = p x := by
      rw [hPush, Measure.ae_ennreal_smul_measure_eq hMassNE]
      exact hPk
    have ha := (hChart.ae_map_iff (p := fun x : E4 => Pk x = p x)).mp haMap
    have hOn : ∀ᵐ z ∂mu, z ∈ Ktor → Pk (physRead z) = p (physRead z) :=
      (ae_restrict_iff' hKtor).mp ha
    have hTorus : (fun z : A => ret Pk z) =ᵐ[mu] fun z => t (physRead z) := by
      filter_upwards [hRetRead Pk, hOn] with z hz hv
      by_cases hk : z ∈ Ktor
      · exact (hz.trans (indicator_of_mem hk _)).trans ((hv hk).trans (hAgree z))
      · have hOut : physRead z ∉ U := fun h => hk (hUK h)
        exact (hz.trans (indicator_of_notMem hk _)).trans ((hAgree z).symm.trans (hp0 _ hOut)).symm
    have hMatched : (fun z : A => ret Pk z) =ᵐ[mu.restrict Ktor] fun z => Pk (physRead z) := by
      filter_upwards [ae_restrict_of_ae (s := Ktor) (hRetRead Pk), ae_restrict_mem hKtor] with z hz hk
      exact hz.trans (indicator_of_mem hk _)
    have hPhys :
        (∫ x : E4, inner ℝ (f x) (Pk x) ∂muK) = ∫ x : E4, inner ℝ (f x) (p x) ∂phys := by
      have he : U.indicator (fun x : E4 => inner ℝ (f x) (p x)) =
          (fun x : E4 => inner ℝ (f x) (p x)) := by
        funext x
        by_cases hx : x ∈ U
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx, hp0 x hx, inner_zero_right]
      calc
        _ = ∫ x : E4, inner ℝ (f x) (p x) ∂muK :=
          integral_congr_ae (hPk.mono (fun x hx => congrArg (inner ℝ (f x)) hx))
        _ = ∫ x : E4, U.indicator (fun y => inner ℝ (f y) (p y)) x ∂muK := by rw [he]
        _ = ∫ x : E4, inner ℝ (f x) (p x) ∂(muK.restrict U) := integral_indicator hU.measurableSet
        _ = _ := by rw [show muK.restrict U = phys from Measure.restrict_restrict_of_subset hUK]
    calc
      _ = ∫ z : A, inner ℝ (ret f z) (ret Pk z) ∂mu :=
        integral_congr_ae (hTorus.mono (fun z hz => congrArg (inner ℝ (ret f z)) hz.symm))
      _ = m0 * ∫ x : E4, inner ℝ (f x) (Pk x) ∂muK := (hPair f Pk (ret Pk) hMatched).2.2
      _ = _ := congrArg (fun x : ℝ => m0 * x) hPhys
  run_tac liftM (recordBoundary "SAME_COMPACT_AND_HAAR_TESTS_WITH_EXACT_RESTRICTED_INTEGRALS")
  constructor
  · intro v hv
    obtain ⟨p, hp, h0, _, hPs⟩ := hPrepare v hv
    have hp0 (x : E4) (hx : x ∉ U) : p x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hp.2.2 h))
    have hpPs0 (x : E4) (hx : x ∉ U) : Ps p x = 0 := star_vanishes a b c hp.2.2 hx
    change (∫ z : A, inner ℝ (ret u z) (Ps v (physRead z)) ∂mu) =
      ∫ z : A, inner ℝ (ret g z) (v (physRead z)) ∂mu
    calc
      _ = m0 * ∫ x : E4, inner ℝ (u x) (Ps p x) ∂phys :=
        hTransport u (Ps p) (Ps v) (star_smooth ha hb hc hp.1).continuous hpPs0 hPs
      _ = m0 * ∫ x : E4, inner ℝ (g x) (p x) ∂phys :=
        congrArg (fun y : ℝ => m0 * y) (hP p hp)
      _ = _ := (hTransport g p v hp.1.continuous hp0 h0).symm
  · intro i v hv
    obtain ⟨p, hp, h0, h1, _⟩ := hPrepare v hv
    have hp0 (x : E4) (hx : x ∉ U) : p x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hp.2.2 h))
    have hp10 (x : E4) (hx : x ∉ U) : part i p x = 0 := first_vanishes hp.2.2 hx i
    change (∫ z : A, inner ℝ (ret (du i) z) (v (physRead z)) ∂mu) =
      -(∫ z : A, inner ℝ (ret u z) (part i v (physRead z)) ∂mu)
    calc
      _ = m0 * ∫ x : E4, inner ℝ (du i x) (p x) ∂phys :=
        hTransport (du i) p v hp.1.continuous hp0 h0
      _ = m0 * -(∫ x : E4, inner ℝ (u x) (part i p x) ∂phys) :=
        congrArg (fun y : ℝ => m0 * y) (hD i p hp)
      _ = -(m0 * ∫ x : E4, inner ℝ (u x) (part i p x) ∂phys) := mul_neg _ _
      _ = _ := congrArg Neg.neg
        (hTransport u (part i p) (part i v) (part_smooth hp.1 i).continuous hp10 (h1 i)).symm

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalWeakJetsEnterTheSamePeriodicHaarProblem
