import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameDeckProjectionPreservesTheActualPhysicalSquareCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1183:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_96f0b93f9d75_B1183_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev DeckGroup (C : Type u) [NormedAddCommGroup C] [NormedSpace ℝ C] :=
  (Physical ≃ₗᵢ[ℝ] Physical) × (C ≃ₗᵢ[ℝ] C)

private def deckLp {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure Physical) (g : DeckGroup C)
    (hg : MeasurePreserving (g.1.symm : Physical → Physical) μ μ) :
    Lp C 2 μ →L[ℝ] Lp C 2 μ :=
  (g.2.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ (E := C) (p := 2) ℝ
      (g.1.symm : Physical → Physical) hg).toContinuousLinearMap

private theorem deckLp_read {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure Physical) (g : DeckGroup C)
    (hg : MeasurePreserving (g.1.symm : Physical → Physical) μ μ) (f : Lp C 2 μ) :
    (fun x => deckLp μ g hg f x) =ᵐ[μ] fun x => g.2 (f (g.1.symm x)) := by
  let b := Lp.compMeasurePreserving (g.1.symm : Physical → Physical) hg f
  exact (g.2.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL b).trans
    ((Lp.coeFn_compMeasurePreserving f hg).fun_comp g.2)

private theorem same_deck_orthogonal_projection {C : Type u}
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]
    (μ : Measure Physical) (Gamma : Subgroup (DeckGroup C)) [Fintype Gamma]
    (hMP : ∀ g : Gamma, MeasurePreserving (g.val.1.symm : Physical → Physical) μ μ) :
    ∃ Avg : Lp C 2 μ →L[ℝ] Lp C 2 μ,
      (∀ f : Lp C 2 μ, (fun x : Physical => Avg f x) =ᵐ[μ]
        fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ g : Gamma, g.val.2 (f (g.val.1.symm x))) ∧
      ‖Avg‖ ≤ 1 ∧ Avg.comp Avg = Avg ∧ Avg.adjoint = Avg ∧
      (∀ f : Lp C 2 μ, Avg f = f ↔ ∀ g : Gamma,
        (fun x => g.val.2 (f (g.val.1.symm x))) =ᵐ[μ] fun x => f x) := by
  classical
  let K := Lp C 2 μ
  let deck (g : Gamma) : K →L[ℝ] K := deckLp μ g.val (hMP g)
  have hRead (g : Gamma) (f : K) :
      (fun x => deck g f x) =ᵐ[μ] fun x => g.val.2 (f (g.val.1.symm x)) :=
    deckLp_read μ g.val (hMP g) f
  have hOne (f : K) : deck 1 f = f := by
    apply Lp.ext
    exact hRead 1 f
  have hMul (g k : Gamma) (f : K) : deck g (deck k f) = deck (g * k) f := by
    apply Lp.ext
    filter_upwards [hRead g (deck k f), (hMP g).quasiMeasurePreserving.ae_eq_comp (hRead k f),
      hRead (g * k) f] with x hOuter hInner hProduct
    change deck g (deck k f) x = deck (g * k) f x
    change deck k f (g.val.1.symm x) = k.val.2 (f (k.val.1.symm (g.val.1.symm x))) at hInner
    rw [hOuter,hInner,hProduct]
    rfl
  have hInner (g : Gamma) (f k : K) : inner ℝ (deck g f) (deck g k) = inner ℝ f k := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x, inner ℝ (f (g.val.1.symm x)) (k (g.val.1.symm x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRead g f,hRead g k] with x hf hk
        rw [hf,hk,g.val.2.inner_map_map]
      _ = _ := (hMP g).integral_comp g.val.1.symm.toHomeomorph.measurableEmbedding
        (fun x => inner ℝ (f x) (k x))
  have hNorm (g : Gamma) (f : K) : ‖deck g f‖ = ‖f‖ := by
    have h := hInner g f f
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    have hs := congrArg Real.sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hs
  have hInverse (g : Gamma) (f k : K) :
      inner ℝ (deck g f) k = inner ℝ f (deck g⁻¹ k) := by
    have he : deck g (deck g⁻¹ k) = k := by simp only [hMul,mul_inv_cancel,hOne]
    calc
      _ = inner ℝ (deck g f) (deck g (deck g⁻¹ k)) := by rw [he]
      _ = _ := hInner g f (deck g⁻¹ k)
  let n : ℝ := Fintype.card Gamma
  have hn : 0 < n := by
    change 0 < (Fintype.card Gamma : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Gamma)
  let Avg : K →L[ℝ] K := n⁻¹ • ∑ g : Gamma, deck g
  have hApply (f : K) : Avg f = n⁻¹ • ∑ g : Gamma, deck g f := by
    simp only [Avg,smul_apply,sum_apply]
  have hAvgRead (f : K) : (fun x => Avg f x) =ᵐ[μ]
      fun x => n⁻¹ • ∑ g : Gamma, g.val.2 (f (g.val.1.symm x)) := by
    rw [hApply]
    have hs : (fun x => (∑ g : Gamma, deck g f) x) =ᵐ[μ]
        fun x => ∑ g : Gamma, g.val.2 (f (g.val.1.symm x)) := by
      refine (Lp.coeFn_finsetSum _ (fun g => deck g f)).trans ?_
      have ha : ∀ᵐ x ∂μ, ∀ g : Gamma, deck g f x = g.val.2 (f (g.val.1.symm x)) :=
        ae_all_iff.mpr (fun g => hRead g f)
      filter_upwards [ha] with x hx
      simp only [Finset.sum_apply,hx]
    exact (Lp.coeFn_smul n⁻¹ (∑ g, deck g f)).trans (hs.fun_comp (fun a : C => n⁻¹ • a))

  have hAvgNorm : ‖Avg‖ ≤ 1 := by
    apply Avg.opNorm_le_bound zero_le_one
    intro f
    rw [hApply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), one_mul]
    calc
      _ ≤ n⁻¹ * ∑ g : Gamma, ‖deck g f‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ = ‖f‖ := by
        simp only [hNorm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change n⁻¹ * (n * ‖f‖) = ‖f‖
        rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  have hDeckAvg (g : Gamma) (f : K) : deck g (Avg f) = Avg f := by
    simp only [hApply,map_smul,map_sum,hMul]
    change n⁻¹ • (∑ k : Gamma, deck ((Equiv.mulLeft g) k) f) = _
    rw [Equiv.sum_comp (Equiv.mulLeft g) (fun k => deck k f)]
  have hFixed (f : K) : Avg f = f ↔ ∀ g : Gamma,
      (fun x => g.val.2 (f (g.val.1.symm x))) =ᵐ[μ] fun x => f x := by
    constructor
    · intro hf g
      have h : deck g f = f := calc
        deck g f = deck g (Avg f) := congrArg (deck g) hf.symm
        _ = Avg f := hDeckAvg g f
        _ = f := hf
      simpa only [h] using (hRead g f).symm
    · intro hf
      have h (g : Gamma) : deck g f = f := Lp.ext ((hRead g f).trans (hf g))
      rw [hApply]
      simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul (R := ℝ),smul_smul]
      change (n⁻¹ * n) • f = f
      rw [inv_mul_cancel₀ hn.ne',one_smul]
  have hIdem : Avg.comp Avg = Avg := by
    apply ContinuousLinearMap.ext
    intro f
    exact (hFixed (Avg f)).mpr fun g => by simpa only [hDeckAvg g f] using (hRead g (Avg f)).symm
  have hAdj : Avg.adjoint = Avg := by
    apply ContinuousLinearMap.ext
    intro k
    apply ext_inner_left ℝ
    intro f
    rw [Avg.adjoint_inner_right]
    simp only [hApply,real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum,hInverse]
    change n⁻¹ * (∑ g : Gamma, inner ℝ f (deck ((Equiv.inv Gamma) g) k)) = _
    rw [Equiv.sum_comp (Equiv.inv Gamma) (fun g => inner ℝ f (deck g k))]
  exact ⟨Avg,hAvgRead,hAvgNorm,hIdem,hAdj,hFixed⟩

run_cmd recordBoundary "ACTUAL_DECK_ORTHOGONAL_PROJECTION_CHECKED"

private theorem same_affine_cutoff_transport {A : Type} [MeasurableSpace A]
    {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} {ν : Measure Physical} {U : Set A} (hU : MeasurableSet U)
    {chart : A → Physical} (hEmb : MeasurableEmbedding chart)
    {mass : ℝ≥0∞} (hMass : mass ≠ 0)
    (hMap : MeasurePreserving chart (μ.restrict U) (mass • ν))
    (read : Lp C 2 μ →L[ℝ] Lp C 2 ν) (ret : Lp C 2 ν →L[ℝ] Lp C 2 μ)
    (hRet : ∀ f : Lp C 2 ν, (fun z => ret f z) =ᵐ[μ] U.indicator (fun z => f (chart z)))
    (hRestore : ∀ f : Lp C 2 μ, (fun z => ret (read f) z) =ᵐ[μ] U.indicator (fun z => f z))
    (chi : Physical → ℝ) (M : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (hM : ∀ f : Lp C 2 μ, (fun z => M f z) =ᵐ[μ] fun z => chi (chart z) • f z) :
    ∃ Cut : Lp C 2 ν →L[ℝ] Lp C 2 ν,
      (∀ f : Lp C 2 ν, (fun x => Cut f x) =ᵐ[ν] fun x => chi x • f x) ∧
      ret.comp Cut = M.comp ret ∧ read.comp ((M.comp M).comp ret) = Cut.comp Cut := by
  let Cut := read.comp (M.comp ret)
  have hInterRead (f : Lp C 2 ν) : (fun z => ret (Cut f) z) =ᵐ[μ] fun z => M (ret f) z := by
    filter_upwards [hRestore (M (ret f)), hM (ret f), hRet f] with z hz hm hf
    change ret (read (M (ret f))) z = M (ret f) z
    by_cases hzu : z ∈ U
    · rw [hz,Set.indicator_of_mem hzu]
    · rw [hz,Set.indicator_of_notMem hzu,hm,hf,Set.indicator_of_notMem hzu,smul_zero]
  have hC (f : Lp C 2 ν) : (fun x => Cut f x) =ᵐ[ν] fun x => chi x • f x := by
    have hSource : ∀ᵐ z ∂μ.restrict U, Cut f (chart z) = chi (chart z) • f (chart z) := by
      filter_upwards [ae_restrict_mem hU, ae_mono Measure.restrict_le_self (hRet (Cut f)),
        ae_mono Measure.restrict_le_self (hInterRead f), ae_mono Measure.restrict_le_self (hM (ret f)),
        ae_mono Measure.restrict_le_self (hRet f)] with z hzu hc hi hm hf
      rw [Set.indicator_of_mem hzu] at hc hf
      rw [← hc,hi,hm,hf]
    have hTarget := (hEmb.ae_map_iff (p := fun x => Cut f x = chi x • f x)).mpr hSource
    rwa [hMap.map_eq, Measure.ae_ennreal_smul_measure_eq hMass] at hTarget
  have hInter (f : Lp C 2 ν) : ret (Cut f) = M (ret f) := Lp.ext (hInterRead f)
  refine ⟨Cut,hC,ContinuousLinearMap.ext hInter,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change read (M (M (ret f))) = read (M (ret (Cut f)))
  rw [hInter f]

run_cmd recordBoundary "ACTUAL_AFFINE_RESTRICTION_AND_CUTOFF_INTERTWINING_CHECKED"

private theorem deck_average_commutes_with_same_cutoff {C : Type u}
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Q : Set Physical} (hQ : MeasurableSet Q)
    (Gamma : Subgroup (DeckGroup C)) [Fintype Gamma]
    (hMP : ∀ g : Gamma, MeasurePreserving (g.val.1.symm : Physical → Physical)
      (volume.restrict Q) (volume.restrict Q))
    (chi : Physical → ℝ) (hChi : ∀ g : Gamma, ∀ x ∈ Q, chi (g.val.1.symm x) = chi x)
    (Avg Cut : Lp C 2 (volume.restrict Q) →L[ℝ] Lp C 2 (volume.restrict Q))
    (hAvg : ∀ f : Lp C 2 (volume.restrict Q), (fun x => Avg f x) =ᵐ[volume.restrict Q]
      fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ g : Gamma, g.val.2 (f (g.val.1.symm x)))
    (hCut : ∀ f : Lp C 2 (volume.restrict Q), (fun x => Cut f x) =ᵐ[volume.restrict Q]
      fun x => chi x • f x) :
    Avg.comp Cut = Cut.comp Avg := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hAlong : ∀ᵐ x ∂volume.restrict Q, ∀ g : Gamma,
      Cut f (g.val.1.symm x) = chi (g.val.1.symm x) • f (g.val.1.symm x) :=
    ae_all_iff.mpr (fun g => (hMP g).quasiMeasurePreserving.ae_eq_comp (hCut f))
  filter_upwards [hAvg (Cut f),hCut (Avg f),hAvg f,ae_restrict_mem hQ,hAlong]
    with x havg hcut hf hqx halong
  change Avg (Cut f) x = Cut (Avg f) x
  rw [havg,hcut,hf]
  have hSum : (∑ g : Gamma, g.val.2 (Cut f (g.val.1.symm x))) =
      chi x • ∑ g : Gamma, g.val.2 (f (g.val.1.symm x)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [halong g,hChi g x hqx,map_smul]
  rw [hSum,smul_comm]

run_cmd recordBoundary "ORIGINAL_AVERAGE_COMMUTES_WITH_PHYSICAL_CUTOFF_CHECKED"

theorem actual_deck_projection_and_affine_Haar_read_preserve_the_same_physical_square_cutoff :
∀ (C : Type u) [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C],
  let E := EuclideanSpace ℝ (Fin 4);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let mu := (volume : Measure A);
  let physRead := fun z : A => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let box : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
  let tor := fun (x : E) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
  ∀ (x0 : E) (L : E ≃L[ℝ] E),
    let coord := fun x : E => x0 + L x;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac →
    Measure.map coord (volume : Measure E) = ENNReal.ofReal (jac⁻¹) • volume →
    let chart := coord ∘ physRead;
    let chartInv := fun x : E => tor (L.symm (x - x0));
    let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹;
    ∀ Q : Set E, IsCompact Q → Q ⊆ coord '' box →
      let U := chart ⁻¹' Q;
      let muQ := (volume : Measure E).restrict Q;
      let H := Lp C 2 mu;
      let K := Lp C 2 muQ;
      MeasurableEmbedding chart ∧
      MeasurePreserving chart (mu.restrict U) (ENNReal.ofReal mass • muQ) ∧
      (∀ z : A, chartInv (chart z) = z) ∧ (∀ x ∈ Q, chart (chartInv x) = x) ∧
      ∃ (read : H →L[ℝ] K) (ret : K →L[ℝ] H),
        (∀ f : H, (fun x : E => read f x) =ᵐ[muQ] fun x => f (chartInv x)) ∧
        (∀ g : K, (fun z : A => ret g z) =ᵐ[mu] U.indicator (fun z => g (chart z))) ∧
        (∀ g : K, ‖ret g‖ = Real.sqrt mass * ‖g‖) ∧
        (∀ f : H, ‖read f‖ ≤ (Real.sqrt mass)⁻¹ * ‖f‖) ∧
        read.comp ret = ContinuousLinearMap.id ℝ K ∧
        (∀ f : H, (fun z : A => ret (read f) z) =ᵐ[mu] U.indicator (fun z => f z)) ∧
        ret.adjoint = mass • read ∧
        (∀ (f : K) (g : H), inner ℝ (ret f) g = mass * inner ℝ f (read g)) ∧
        ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (C ≃ₗᵢ[ℝ] C))) [Fintype Gamma],
          (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
          (∀ h : Gamma, MeasurePreserving (h.val.1.symm : E → E) muQ muQ) →
          let act := fun (h : Gamma) (v : E → C) x => h.val.2 (v (h.val.1.symm x));
          ∃ Avg : K →L[ℝ] K,
            (∀ f : K, (fun x : E => Avg f x) =ᵐ[muQ]
              (fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x)) ∧
            ‖Avg‖ ≤ 1 ∧ Avg.comp Avg = Avg ∧ Avg.adjoint = Avg ∧
            (∀ f : K, Avg f = f ↔ ∀ h : Gamma, act h f =ᵐ[muQ] (fun x => f x)) ∧
            ∀ (chi : E → ℝ) (M : H →L[ℝ] H),
              (∀ h : Gamma, ∀ x ∈ Q, chi (h.val.1.symm x) = chi x) →
              (∀ f : H, (fun z : A => M f z) =ᵐ[mu] fun z => chi (chart z) • f z) →
              ∃ Cut : K →L[ℝ] K,
                (∀ f : K, (fun x : E => Cut f x) =ᵐ[muQ] fun x => chi x • f x) ∧
                ret.comp Cut = M.comp ret ∧ Avg.comp Cut = Cut.comp Avg ∧
                read.comp ((M.comp M).comp ret) = Cut.comp Cut ∧
                ∀ f : K, (∀ h : Gamma, act h f =ᵐ[muQ] (fun x => f x)) →
                  (fun x : E => Avg (read ((M.comp M) (ret f))) x) =ᵐ[muQ]
                    (fun x => (chi x)^2 • f x)
:= by
  classical
  intro C iC iInner cC E A mu physRead box tor x0 L coord jac hJac hVol chart chartInv mass Q hQ hQbox
    U muQ H K
  obtain ⟨hEmb,hMap,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hComp,hRestore,hAdj,hPair,_⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      C x0 L hJac hVol Q hQ hQbox
  refine ⟨hEmb,hMap,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hComp,hRestore,hAdj,hPair,?_⟩
  intro Gamma ft _hDeckQ hMP act
  obtain ⟨Avg,hAvg,hAvgNorm,hIdem,hSelf,hFixed⟩ := same_deck_orthogonal_projection muQ Gamma hMP
  refine ⟨Avg,hAvg,hAvgNorm,hIdem,hSelf,hFixed,?_⟩
  intro chi M hChi hM
  have hMass : 0 < mass := by
    change 0 < ((2 * Real.pi)^4)⁻¹ * jac⁻¹
    exact mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hU : MeasurableSet U := hEmb.measurable hQ.isClosed.measurableSet
  obtain ⟨Cut,hCut,hRetCut,hSquare⟩ := same_affine_cutoff_transport hU hEmb
    (ENNReal.ofReal_pos.mpr hMass).ne' hMap read ret hRet hRestore chi M hM
  have hComm := deck_average_commutes_with_same_cutoff hQ.isClosed.measurableSet
    Gamma hMP chi hChi Avg Cut hAvg hCut
  refine ⟨Cut,hCut,hRetCut,hComm,hSquare,?_⟩
  intro f hf
  have hSquareAt : read ((M.comp M) (ret f)) = Cut (Cut f) := DFunLike.congr_fun hSquare f
  have hCommAt (g : K) : Avg (Cut g) = Cut (Avg g) := DFunLike.congr_fun hComm g
  rw [hSquareAt,hCommAt (Cut f),hCommAt f,(hFixed f).mpr hf]
  filter_upwards [hCut (Cut f),hCut f] with x hOuter hInner
  rw [hOuter,hInner,smul_smul,pow_two]

run_cmd recordBoundary "ORIGINAL_DECK_INVARIANT_PHYSICAL_SQUARE_READ_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameDeckProjectionPreservesTheActualPhysicalSquareCutoff
