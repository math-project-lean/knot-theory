import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSuppliesActualAdjointCoulombData
import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombTargetIsItsActualCompleteBesovGraph
import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces

private def liveBoundary (name : String) : IO Unit := do
  if (← IO.currentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e45145a1750d_B1097_LIVE.log" .append fun out => do
      out.putStrLn name
      out.flush

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1097_BOUNDARY " ++ name)
  out.flush
  liftM <| liveBoundary name

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev S := ↥(Metric.sphere (0 : E) 1)
private abbrev μ : Measure E := (volume : Measure E).restrict B
private abbrev σ : Measure S := (volume : Measure E).toSphere
private abbrev C := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
local instance : MeasurableSpace C := borel C
local instance : BorelSpace C := ⟨rfl⟩

private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev G := WithLp 2 (F × M)
private abbrev vol : ℝ := (μ univ).toReal
private abbrev b := S4StereographicMetric.basis
private abbrev d (ψ : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ ψ x (b i)
private abbrev Test (ψ : E → ℝ) :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B
private abbrev ScalarWeak : Set A := {a | ∀ φ : E → ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
  ∀ i : Fin 4, (∫ x : E, (a i.succ : F) x * φ x ∂μ) =
    -(∫ x : E, (a 0 : F) x * d φ i x ∂μ)}

private abbrev I := Fin (Module.finrank ℝ C)
private abbrev basis := stdOrthonormalBasis ℝ C
private abbrev coord (j : I) (z : C) : ℝ := (basis.repr z) j
private abbrev pack (v : I → ℝ) : C := ∑ j : I, v j • basis j
private def coordL (j : I) : C →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : I => ℝ) j).comp basis.repr.toContinuousLinearEquiv.toContinuousLinearMap

private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev U (p : ℝ) := Lp C (ep p) μ
private abbrev B₀ (p : ℝ) := Lp C (ep p) σ
private abbrev B₁ (p : ℝ) := Lp C (ep p) (σ.prod σ)
private abbrev Jets (p : ℝ) := U p × ((Fin 4 → U p) × (Fin 4 → Fin 4 → U p))
private abbrev VN (p : ℝ) (f : E → C) := (eLpNorm f (ep p) μ).toReal
private abbrev jetSize (p : ℝ) (a : Jets p) :=
  ‖a.1‖ + (∑ i : Fin 4, ‖a.2.1 i‖) + ∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖
private abbrev angle (x y : S) := Real.arccos (inner ℝ (x : E) (y : E))
private abbrev VB (p : ℝ) (h : S → C) :=
  (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) + ∫⁻ q : S × S,
    ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p / (angle q.1 q.2) ^ (p + 2)) ∂(σ.prod σ)
private abbrev Weak {p : ℝ} (u g : U p) (i : Fin 4) :=
  ∀ φ, Test φ → (∫ x : E, φ x • g x ∂μ) = -(∫ x : E, d φ i x • u x ∂μ)
private abbrev WeakJets (p : ℝ) : Set (Jets p) :=
  {a | (∀ i, Weak a.1 (a.2.1 i) i) ∧ (∀ i j, Weak (a.2.1 i) (a.2.2 i j) j)}

private abbrev readH {H : Submodule ℝ A} (v : I → H) (k : Fin 5) (x : E) :=
  pack fun j => ((v j).val k : F) x
private abbrev readTrace {H : Submodule ℝ A} (trace : H →L[ℝ] M) (v : I → H) (θ : S) :=
  pack fun j => (trace (v j)) θ
private abbrev bulkDatum {P : Submodule ℝ G} (datum : I → P) (f : E → C) :=
  ∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E → ℝ) =ᵐ[μ] (fun x => coord j (f x))
private abbrev boundaryDatum {P : Submodule ℝ G} (datum : I → P) (h : S → C) :=
  ∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ] (fun θ => -(coord j (h θ)))
private abbrev green {H : Submodule ℝ A} (trace : H →L[ℝ] M) (f : E → C) (h : S → C)
    (grad : Fin 4 → E → C) (v : I → H) :=
  (∑ i : Fin 4, ∫ x : E, inner ℝ (grad i x) (readH v i.succ x) ∂μ) =
    -(∫ θ : S, inner ℝ (h θ) (readTrace trace v θ) ∂σ) -
    (∫ x : E, inner ℝ (f x) (readH v 0 x) ∂μ)

private abbrev VectorSupply {H : Submodule ℝ A} {P : Submodule ℝ G}
    (avg : H →L[ℝ] ℝ) (trace : H →L[ℝ] M)
    (lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap)) (p K : ℝ) : Prop :=
  ∀ (f : E → C) (h : S → C),
    MemLp f 2 μ → MemLp f (ep p) μ → Measurable h → MemLp h 2 σ → VB p h < ⊤ →
    (∫ x : E, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
    ∃ datum : I → P, bulkDatum datum f ∧ boundaryDatum datum h ∧
      let u := fun j : I => (lift datum j).val
      (∀ j, avg (u j) = 0) ∧ (∫ x : E, readH u 0 x ∂μ) = 0 ∧
      (∀ v : I → H, green trace f h (fun i => readH u i.succ) v) ∧
      (∀ w : I → H, (∀ j, avg (w j) = 0) →
        (∀ v : I → H, green trace f h (fun i => readH w i.succ) v) → w = u) ∧
      ∃ (u₀ : E → C) (u₁ : Fin 4 → E → C) (u₂ : Fin 4 → Fin 4 → E → C),
        u₀ =ᵐ[μ] readH u 0 ∧ (∀ i : Fin 4, u₁ i =ᵐ[μ] readH u i.succ) ∧
        MemLp u₀ (ep p) μ ∧ (∀ i, MemLp (u₁ i) (ep p) μ) ∧
        (∀ i j, MemLp (u₂ i j) (ep p) μ) ∧
        (∀ i j, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
          (∫ x : E, ψ x • u₂ i j x ∂μ) = -(∫ x : E, d ψ j x • u₁ i x ∂μ)) ∧
        (∀ᵐ x : E ∂μ, (∑ i : Fin 4, u₂ i i x) = f x) ∧
        VN p u₀ + (∑ i : Fin 4, VN p (u₁ i)) + (∑ i : Fin 4, ∑ j : Fin 4, VN p (u₂ i j)) ≤
          (Module.finrank ℝ C : ℝ) * K * (VN p f + (VB p h).toReal ^ (1 / p))

private theorem finite_volume : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : E) 1).measure_lt_top

local instance : IsFiniteMeasure μ := finite_volume

private theorem two_le_ep {p : ℝ} (hp : 2 < p) : (2 : ℝ≥0∞) ≤ ep p :=
  by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.le

private theorem ep_ge_one {p : ℝ} (hp : 2 < p) : (1 : ℝ≥0∞) ≤ ep p :=
  (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_ep hp)

private theorem pack_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : I → α → ℝ} (hf : ∀ j, Integrable (f j) ν) :
    (∫ x, pack (fun j => f j x) ∂ν) = pack (fun j => ∫ x, f j x ∂ν) := by
  unfold pack
  rw [integral_finsetSum Finset.univ (fun j _ => (hf j).smul_const (basis j))]
  exact Finset.sum_congr rfl (fun j _ => integral_smul_const (f j) (basis j))

private theorem pairing_readH {H : Submodule ℝ A} (u : I → H)
    (k : Fin 5) (φ : E → ℝ) (hφ : MemLp φ 2 μ) :
    (∫ x : E, φ x • readH u k x ∂μ) =
      pack (fun j => ∫ x : E, ((u j).val k : F) x * φ x ∂μ) := by
  calc
    _ = ∫ x : E, pack (fun j => ((u j).val k : F) x * φ x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [readH, pack, Finset.smul_sum, smul_smul, mul_comm (φ x)]
    _ = _ := pack_integral fun j =>
      ((Lp.memLp ((u j).val k)).fun_mul (r := 1) hφ).integrable (by simp)

private theorem readH_first_weak {H : Submodule ℝ A} (hH : (H : Set A) = ScalarWeak)
    (u : I → H) (i : Fin 4) (φ : E → ℝ) (hφ : Test φ) :
    (∫ x : E, φ x • readH u i.succ x ∂μ) = -(∫ x : E, d φ i x • readH u 0 x ∂μ) := by
  have hDφ : ContDiff ℝ ∞ (d φ i) :=
    (((contDiff_infty_iff_fderiv.mp hφ.1).2).clm_apply contDiff_const)
  have hDφc : HasCompactSupport (d φ i) := hφ.2.1.fderiv_apply ℝ (b i)
  have hEq (j : I) := (show (u j).val ∈ ScalarWeak from hH ▸ (u j).property)
    φ hφ.1 hφ.2.1 hφ.2.2 i
  rw [pairing_readH u i.succ φ (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1),
    pairing_readH u 0 (d φ i) (hDφ.continuous.memLp_of_hasCompactSupport hDφc)]
  simp only [pack, hEq, neg_smul, Finset.sum_neg_distrib]

run_cmd recordBoundary "ORIGINAL_SCALAR_JET_TO_ADJOINT_WEAK_TEST"

private theorem smul_integral_congr {v w : E → C} (h : v =ᵐ[μ] w) (ψ : E → ℝ) :
    (∫ x : E, ψ x • v x ∂μ) = ∫ x : E, ψ x • w x ∂μ :=
  integral_congr_ae (h.mono fun x hx => congrArg (ψ x • ·) hx)

private structure Readout {H : Submodule ℝ A} {P : Submodule ℝ G} {avg : H →L[ℝ] ℝ}
    (trace : H →L[ℝ] M) (lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap))
    (p K : ℝ) [Fact (1 ≤ ep p)] {W : Submodule ℝ (Jets p)}
    (avgV : W →L[ℝ] C) (lapV : W →L[ℝ] U p)
    (f : U p) (h : B₀ p) (size : ℝ) where
  datum : I → P
  solution : LinearMap.ker avgV.toLinearMap
  bulk : bulkDatum datum f
  boundary : boundaryDatum datum h
  value : (fun x : E => solution.val.val.1 x) =ᵐ[μ] readH (fun j => (lift datum j).val) 0
  grad : ∀ i : Fin 4, (fun x : E => solution.val.val.2.1 i x) =ᵐ[μ]
    readH (fun j => (lift datum j).val) i.succ
  lap : lapV solution.val = f
  identity : ∀ v : I → H, green trace f h (fun i x => solution.val.val.2.1 i x) v
  bound : ‖solution.val.val‖ ≤ 3 * (Module.finrank ℝ C : ℝ) * K * size

set_option linter.style.haveILetI false in
private theorem obtain_readout {H : Submodule ℝ A} {P : Submodule ℝ G}
    (avg : H →L[ℝ] ℝ) (trace : H →L[ℝ] M)
    (lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap))
    (p K : ℝ) (hp : 2 < p) (hK : 0 < K) [Fact (1 ≤ ep p)]
    (hH : (H : Set A) = ScalarWeak) (hVector : VectorSupply avg trace lift p K)
    (W : Submodule ℝ (Jets p)) (hW : (W : Set (Jets p)) = WeakJets p)
    (hNorm : ∀ a : W, ‖a‖ ≤ jetSize p a.val)
    (avgV : W →L[ℝ] C) (lapV : W →L[ℝ] U p)
    (hAvg : ∀ a : W, avgV a = vol⁻¹ • (∫ x : E, a.val.1 x ∂μ))
    (hLap : ∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i)
    (f : U p) (h : B₀ p) (size : ℝ)
    (hBalance : (∫ x : E, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0)
    (hFB : ‖f‖ ≤ size)
    (hVB : ∀ h' : S → C, (fun θ : S => h θ) =ᵐ[σ] h' →
      VB p h' < ⊤ ∧ (VB p h').toReal ^ (1 / p) ≤ 2 * size) :
    Nonempty (Readout trace lift p K avgV lapV f h size) := by
  classical
  let hmeas := Lp.aestronglyMeasurable h
  let h' := hmeas.mk (fun θ : S => h θ)
  have haeh : (fun θ : S => h θ) =ᵐ[σ] h' := hmeas.ae_eq_mk
  have hh : Measurable h' := hmeas.stronglyMeasurable_mk.measurable
  have hf₂ : MemLp (fun x : E => f x) 2 μ := (Lp.memLp f).mono_exponent (two_le_ep hp)
  have hh₂ : MemLp h' 2 σ :=
    (memLp_congr_ae haeh).mp ((Lp.memLp h).mono_exponent (two_le_ep hp))
  obtain ⟨hFin, hVB'⟩ := hVB h' haeh
  have hBalance' : (∫ x : E, f x ∂μ) + (∫ θ : S, h' θ ∂σ) = 0 := by
    rw [← integral_congr_ae haeh]
    exact hBalance
  obtain ⟨datum, hBulk, hBoundary', _, hMean, hGreen, _, u₀, u₁, u₂,
      h₀r, h₁r, h₀, h₁, h₂, hWeak2, hTrace, hBound⟩ :=
    hVector (fun x : E => f x) h' hf₂ (Lp.memLp f) hh hh₂ hFin hBalance'
  let u : I → H := fun j => (lift datum j).val
  let z : Jets p := (h₀.toLp u₀, (fun i => (h₁ i).toLp (u₁ i),
    fun i j => (h₂ i j).toLp (u₂ i j)))
  have hz₀ : (fun x : E => z.1 x) =ᵐ[μ] u₀ := MemLp.coeFn_toLp h₀
  have hz₁ (i : Fin 4) : (fun x : E => z.2.1 i x) =ᵐ[μ] u₁ i :=
    MemLp.coeFn_toLp (h₁ i)
  have hz₂ (i j : Fin 4) : (fun x : E => z.2.2 i j x) =ᵐ[μ] u₂ i j :=
    MemLp.coeFn_toLp (h₂ i j)
  have hzr₀ : (fun x : E => z.1 x) =ᵐ[μ] readH u 0 := hz₀.trans h₀r
  have hzr₁ (i : Fin 4) : (fun x : E => z.2.1 i x) =ᵐ[μ] readH u i.succ :=
    (hz₁ i).trans (h₁r i)
  have hz : z ∈ W := by
    change z ∈ (W : Set (Jets p))
    rw [hW]
    refine ⟨?_, ?_⟩
    · intro i φ hφ
      rw [smul_integral_congr (hzr₁ i), smul_integral_congr hzr₀]
      exact readH_first_weak hH u i φ hφ
    · intro i j φ hφ
      rw [smul_integral_congr (hz₂ i j), smul_integral_congr (hz₁ i)]
      exact hWeak2 i j φ hφ.1 hφ.2.1 hφ.2.2
  let a : W := ⟨z, hz⟩
  have hZero : avgV a = 0 := by
    rw [hAvg]
    change vol⁻¹ • (∫ x : E, z.1 x ∂μ) = 0
    rw [integral_congr_ae hzr₀, hMean, smul_zero]
  let w : LinearMap.ker avgV.toLinearMap := ⟨a, hZero⟩
  have hDiag : lapV a = f := by
    rw [hLap]
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 => z.2.2 i i),
      ae_all_iff.2 (fun i : Fin 4 => hz₂ i i), hTrace] with x hs hr ht
    have he : (∑ i : Fin 4, z.2.2 i i) x = (∑ i : Fin 4, z.2.2 i i x) := by
      simpa only [Finset.sum_apply] using hs
    exact he.trans ((Finset.sum_congr rfl fun i _ => hr i).trans ht)
  have hBoundary : boundaryDatum datum h := fun j =>
    (hBoundary' j).trans (haeh.symm.mono fun θ hθ => congrArg (fun z => -coord j z) hθ)
  have hGreen' (v : I → H) : green trace f h (fun i x => a.val.2.1 i x) v := by
    have hl : (∑ i : Fin 4, ∫ x : E, inner ℝ (a.val.2.1 i x) (readH v i.succ x) ∂μ) =
        ∑ i : Fin 4, ∫ x : E, inner ℝ (readH u i.succ x) (readH v i.succ x) ∂μ := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      exact (hzr₁ i).mono fun x hx => congrArg (fun z => inner ℝ z (readH v i.succ x)) hx
    have hr : (∫ θ : S, inner ℝ (h θ) (readTrace trace v θ) ∂σ) =
        ∫ θ : S, inner ℝ (h' θ) (readTrace trace v θ) ∂σ :=
      integral_congr_ae (haeh.mono fun θ hθ => congrArg (fun z => inner ℝ z (readTrace trace v θ)) hθ)
    unfold green
    rw [hl, hr]
    exact hGreen v
  have hv : ‖z.1‖ = VN p u₀ := Lp.norm_toLp u₀ h₀
  have hg (i : Fin 4) : ‖z.2.1 i‖ = VN p (u₁ i) := Lp.norm_toLp (u₁ i) (h₁ i)
  have hhh (i j : Fin 4) : ‖z.2.2 i j‖ = VN p (u₂ i j) := Lp.norm_toLp (u₂ i j) (h₂ i j)
  have hfb : VN p (fun x : E => f x) ≤ size :=
    (Lp.norm_def f).symm.le.trans hFB
  have hN :
      ‖z‖ ≤ 3 * (Module.finrank ℝ C : ℝ) * K * size := by
    calc
      _ ≤ jetSize p z := hNorm a
      _ ≤ (Module.finrank ℝ C : ℝ) * K * (VN p (fun x : E => f x) + (VB p h').toReal ^ (1 / p)) := by
        simpa only [jetSize, hv, hg, hhh] using hBound
      _ ≤ (Module.finrank ℝ C : ℝ) * K * (size + 2 * size) :=
        mul_le_mul_of_nonneg_left (add_le_add hfb hVB') (mul_nonneg (by positivity) hK.le)
      _ = _ := by ring
  exact ⟨⟨datum, w, hBulk, hBoundary, hzr₀, hzr₁, hDiag, hGreen', hN⟩⟩

run_cmd recordBoundary "ACTUAL_SIGNED_DATA_AND_MEAN_ZERO_WEAK_JET"

private def lowerLp {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ν : Measure X} [IsFiniteMeasure ν] (p : ℝ) (hp : 2 < p) :
    Lp D (ep p) ν →ₗ[ℝ] Lp D 2 ν where
  toFun f := ((Lp.memLp f).mono_exponent (two_le_ep hp)).toLp f
  map_add' f g := by
    apply Lp.ext
    let hf := (Lp.memLp f).mono_exponent (two_le_ep hp)
    let hg := (Lp.memLp g).mono_exponent (two_le_ep hp)
    let hfg := (Lp.memLp (f + g)).mono_exponent (two_le_ep hp)
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hfg.coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add (hf.toLp f) (hg.toLp g)] with x hx hy hxy hsum hsum'
    change (hfg.toLp (⇑(f + g))) x = ((hf.toLp f) + (hg.toLp g)) x
    simp only [Pi.add_apply] at hsum hsum'
    rw [hxy, hsum, hsum', hx, hy]
  map_smul' r f := by
    apply Lp.ext
    let hf := (Lp.memLp f).mono_exponent (two_le_ep hp)
    let hrf := (Lp.memLp (r • f)).mono_exponent (two_le_ep hp)
    filter_upwards [hf.coeFn_toLp, hrf.coeFn_toLp,
      Lp.coeFn_smul r f, Lp.coeFn_smul r (hf.toLp f)] with x hx hr hsm hsm'
    change (hrf.toLp (⇑(r • f))) x = (r • hf.toLp f) x
    simp only [Pi.smul_apply] at hsm hsm'
    rw [hr, hsm, hsm', hx]

private theorem lowerLp_read {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ν : Measure X} [IsFiniteMeasure ν] (p : ℝ) (hp : 2 < p) (f : Lp D (ep p) ν) :
    (fun x : X => (lowerLp p hp f) x) =ᵐ[ν] fun x : X => f x :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (two_le_ep hp))

private theorem lowerLp_injective {X D : Type*} [MeasurableSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {ν : Measure X} [IsFiniteMeasure ν]
    (p : ℝ) (hp : 2 < p) :
    Function.Injective (lowerLp (D := D) (ν := ν) p hp) := by
  intro f g h
  apply Lp.ext
  have hRead : (fun x : X => lowerLp p hp f x) =ᵐ[ν] fun x : X => lowerLp p hp g x := by
    rw [h]
  exact (lowerLp_read p hp f).symm.trans (hRead.trans (lowerLp_read p hp g))

private def scalarRead {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (p : ℝ) (hp : 2 < p) (j : I) : Lp C (ep p) ν →ₗ[ℝ] Lp ℝ 2 ν :=
  ((coordL j).compLpL 2 ν).toLinearMap.comp (lowerLp p hp)

private theorem scalarRead_ae {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (p : ℝ) (hp : 2 < p) (j : I) (f : Lp C (ep p) ν) :
    (fun x : X => scalarRead p hp j f x) =ᵐ[ν] fun x => coord j (f x) :=
  ((coordL j).coeFn_compLpL (lowerLp p hp f)).trans
    ((lowerLp_read p hp f).mono fun _ hx => congrArg (coordL j) hx)

private def signedCoords (p : ℝ) (hp : 2 < p) [Fact (1 ≤ ep p)]
    (Trace : Submodule ℝ (B₀ p × B₁ p)) : (U p × Trace) →ₗ[ℝ] (I → G) :=
  LinearMap.pi fun j =>
    let bulk := (scalarRead p hp j).comp (LinearMap.fst ℝ (U p) Trace)
    let boundary := (scalarRead p hp j).comp
      ((LinearMap.fst ℝ (B₀ p) (B₁ p)).comp (Trace.subtype.comp
        (LinearMap.snd ℝ (U p) Trace)))
    (WithLp.linearEquiv 2 ℝ (F × M)).symm.toLinearMap.comp (bulk.prod (-boundary))

private theorem datum_eq_signedCoords {P : Submodule ℝ G}
    (p : ℝ) (hp : 2 < p) [Fact (1 ≤ ep p)]
    (Trace : Submodule ℝ (B₀ p × B₁ p)) (y : U p × Trace)
    (datum : I → P)
    (hf : bulkDatum datum y.1) (hh : boundaryDatum datum y.2.val.1) :
    ∀ j : I, (datum j).val = signedCoords p hp Trace y j := by
  intro j
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (WithLp.ofLp (datum j).val).1 = scalarRead p hp j y.1
    exact Lp.ext ((hf j).trans (scalarRead_ae p hp j y.1).symm)
  · change (WithLp.ofLp (datum j).val).2 = -(scalarRead p hp j y.2.val.1)
    apply Lp.ext
    exact (hh j).trans ((Lp.coeFn_neg _).trans
      ((scalarRead_ae p hp j y.2.val.1).mono fun θ hθ => congrArg Neg.neg hθ)).symm

private def readComponent {H : Submodule ℝ A} (k : Fin 5) (j : I) :
    (I → H) →ₗ[ℝ] Lp C 2 μ :=
  let Cj : ℝ →L[ℝ] C := (1 : ℝ →L[ℝ] ℝ).smulRight (basis j)
  (Cj.compLpL 2 μ).toLinearMap.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) k).toLinearMap.comp
      (H.subtype.comp (LinearMap.proj j)))

private def readHLinear {H : Submodule ℝ A} (k : Fin 5) :
    (I → H) →ₗ[ℝ] Lp C 2 μ := ∑ j : I, readComponent k j

private theorem readHLinear_ae {H : Submodule ℝ A} (k : Fin 5) (u : I → H) :
    (fun x : E => readHLinear k u x) =ᵐ[μ] readH u k := by
  have hComponent (j : I) :
      (fun x : E => readComponent k j u x) =ᵐ[μ]
        (fun x : E => ((u j).val k : F) x • basis j) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (basis j)).coeFn_compLpL ((u j).val k)
  have he : readHLinear k u = ∑ j : I, readComponent k j u := by
    simp only [readHLinear, LinearMap.coe_sum, Finset.sum_apply]
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : I => readComponent k j u),
    ae_all_iff.2 hComponent] with x hx h
  have hs : (∑ j : I, readComponent k j u) x = ∑ j : I, readComponent k j u x := by
    simpa only [Finset.sum_apply] using hx
  exact hs.trans (Finset.sum_congr rfl fun j _ => h j)

run_cmd recordBoundary "ACTUAL_LP_COMPONENTS_AND_LINEAR_READS"

private abbrev gapRead (p : ℝ) (h : S → C) (q : S × S) :=
  ((angle q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1)

private structure TargetGraph (p : ℝ) [Fact (1 ≤ ep p)] where
  trace : Submodule ℝ (B₀ p × B₁ p)
  carrier : (trace : Set (B₀ p × B₁ p)) =
    {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gapRead p (fun θ : S => a.1 θ)}
  closed : IsClosed (trace : Set (B₀ p × B₁ p))
  complete : CompleteSpace trace
  bound : ∀ (a : trace) (h : S → C), (fun θ : S => a.val.1 θ) =ᵐ[σ] h →
    VB p h < ⊤ ∧ ‖a‖ ≤ (VB p h).toReal ^ (1 / p) ∧ (VB p h).toReal ^ (1 / p) ≤ 2 * ‖a‖
  defect : U p × trace →L[ℝ] C
  defect_read : ∀ y : U p × trace, defect y =
    (∫ x : E, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)
  compatible_closed : IsClosed ((LinearMap.ker defect.toLinearMap) : Set (U p × trace))
  compatible_complete : CompleteSpace (LinearMap.ker defect.toLinearMap)

private theorem actual_target_graph (p : ℝ) (hp : 2 < p) [Fact (1 ≤ ep p)] :
    Nonempty (TargetGraph p) := by
  obtain ⟨Trace, hTrace, hTraceClosed, hTraceComplete, _, hBesov, defect, hDefect,
      hYaClosed, hYaComplete, _⟩ :=
    OriginalAdjointCoulombTargetIsItsActualCompleteBesovGraph.same_original_unit_ball_coulomb_target_is_its_closed_angular_besov_graph
      p hp
  exact ⟨⟨Trace, hTrace, hTraceClosed, hTraceComplete, hBesov, defect, hDefect, hYaClosed, hYaComplete⟩⟩

private structure DomainGraph (p : ℝ) [Fact (1 ≤ ep p)] where
  jets : Submodule ℝ (Jets p)
  carrier : (jets : Set (Jets p)) = WeakJets p
  closed : IsClosed (jets : Set (Jets p))
  complete : CompleteSpace jets
  injective : Function.Injective (fun a : jets => a.val.1)
  norm_le : ∀ a : jets, ‖a‖ ≤ jetSize p a.val
  average : jets →L[ℝ] C
  lap : jets →L[ℝ] U p
  average_read : ∀ a : jets, average a = vol⁻¹ • (∫ x : E, a.val.1 x ∂μ)
  lap_read : ∀ a : jets, lap a = ∑ i : Fin 4, a.val.2.2 i i
  mean_closed : IsClosed ((LinearMap.ker average.toLinearMap) : Set jets)
  mean_complete : CompleteSpace (LinearMap.ker average.toLinearMap)

private theorem actual_domain_graph (p : ℝ) (hp : 2 < p) [Fact (1 ≤ ep p)] :
    Nonempty (DomainGraph p) := by
  obtain ⟨_, W, hW, hWClosed, hWComplete, hInj, hNorm, _, avgV, lapV, hAvgV, hLapV,
      hWaClosed, hWaComplete, _⟩ :=
    OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph.same_original_mean_zero_adjoint_W2p_is_the_complete_weak_jet_domain
      p hp
  exact ⟨⟨W, hW, hWClosed, hWComplete, hInj, (fun a => (hNorm a).1), avgV, lapV,
    hAvgV, hLapV, hWaClosed, hWaComplete⟩⟩

run_cmd recordBoundary "ACTUAL_COMPLETE_TARGET_AND_DOMAIN_GRAPHS"

private abbrev SolverConclusion {H : Submodule ℝ A} {P : Submodule ℝ G}
    {avg : H →L[ℝ] ℝ} (trace : H →L[ℝ] M)
    (lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap))
    (p K : ℝ) [Fact (1 ≤ ep p)] {Trace : Submodule ℝ (B₀ p × B₁ p)}
    {W : Submodule ℝ (Jets p)} (defect : U p × Trace →L[ℝ] C)
    (avgV : W →L[ℝ] C) (lapV : W →L[ℝ] U p) : Prop :=
  let Ya := LinearMap.ker defect.toLinearMap
  let Wa := LinearMap.ker avgV.toLinearMap
  ∃ J : Ya →L[ℝ] Wa,
    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C : ℝ) * K * ‖y.val‖) ∧
    ∀ y : Ya,
      let f : E → C := y.val.1
      let h : S → C := y.val.2.val.1
      let a : W := (J y).val
      lapV a = y.val.1 ∧
      ∃ datum : I → P, bulkDatum datum f ∧ boundaryDatum datum h ∧
        let u := fun j : I => (lift datum j).val
        ((fun x : E => a.val.1 x) =ᵐ[μ] readH u 0) ∧
        (∀ i : Fin 4, (fun x : E => a.val.2.1 i x) =ᵐ[μ] readH u i.succ) ∧
        (∀ v : I → H, green trace f h (fun i x => a.val.2.1 i x) v)

private def linear_of_injective_read
    {D W R : Type*} [AddCommMonoid D] [Module ℝ D]
    [AddCommMonoid W] [Module ℝ W] [AddCommMonoid R] [Module ℝ R]
    (f : D → W) (read : W →ₗ[ℝ] R) (hinj : Function.Injective read)
    (observe : D →ₗ[ℝ] R) (h : ∀ x, read (f x) = observe x) : D →ₗ[ℝ] W where
  toFun := f
  map_add' x y := hinj <| calc
    read (f (x + y)) = observe (x + y) := h (x + y)
    _ = observe x + observe y := map_add observe x y
    _ = read (f x) + read (f y) := congrArg₂ (· + ·) (h x).symm (h y).symm
    _ = read (f x + f y) := (map_add read (f x) (f y)).symm
  map_smul' r x := hinj <| calc
    read (f (r • x)) = observe (r • x) := h (r • x)
    _ = r • observe x := map_smul observe r x
    _ = r • read (f x) := congrArg (r • ·) (h x).symm
    _ = read (r • f x) := (map_smul read r (f x)).symm

set_option linter.unusedTactic false in
private theorem bounded_solver {H : Submodule ℝ A} {P : Submodule ℝ G}
    (avg : H →L[ℝ] ℝ) (trace : H →L[ℝ] M)
    (lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap))
    (p K : ℝ) (hp : 2 < p) (hK : 0 < K) [Fact (1 ≤ ep p)]
    (hH : (H : Set A) = ScalarWeak) (hVector : VectorSupply avg trace lift p K)
    (Trace : Submodule ℝ (B₀ p × B₁ p))
    (hBesov : ∀ (a : Trace) (h : S → C), (fun θ : S => a.val.1 θ) =ᵐ[σ] h →
      VB p h < ⊤ ∧ ‖a‖ ≤ (VB p h).toReal ^ (1 / p) ∧
        (VB p h).toReal ^ (1 / p) ≤ 2 * ‖a‖)
    (W : Submodule ℝ (Jets p)) (hW : (W : Set (Jets p)) = WeakJets p)
    (hInj : Function.Injective (fun a : W => a.val.1))
    (hNorm : ∀ a : W, ‖a‖ ≤ jetSize p a.val)
    (defect : U p × Trace →L[ℝ] C) (avgV : W →L[ℝ] C) (lapV : W →L[ℝ] U p)
    (hDef : ∀ y : U p × Trace, defect y =
      (∫ x : E, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ))
    (hAvg : ∀ a : W, avgV a = vol⁻¹ • (∫ x : E, a.val.1 x ∂μ))
    (hLap : ∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) :
    SolverConclusion trace lift p K defect avgV lapV := by
  classical
  run_tac liftM <| liveBoundary "SOLVER_PROOF_BEGIN"
  let Ya := LinearMap.ker defect.toLinearMap
  let Wa := LinearMap.ker avgV.toLinearMap
  have hOut (y : Ya) : Nonempty (Readout trace lift p K avgV lapV
      y.val.1 y.val.2.val.1 ‖y.val‖) := by
    have hy : defect y.val = 0 := y.property
    rw [hDef] at hy
    refine obtain_readout avg trace lift p K hp hK hH hVector W hW hNorm avgV lapV hAvg hLap
      y.val.1 y.val.2.val.1 ‖y.val‖ hy (norm_fst_le y.val) ?_
    intro h hh
    have hB := hBesov y.val.2 h hh
    exact ⟨hB.1, hB.2.2.trans (mul_le_mul_of_nonneg_left (norm_snd_le y.val) (by norm_num))⟩
  run_tac liftM <| liveBoundary "EVERY_DATUM_HAS_ACTUAL_READOUT"
  let out (y : Ya) := Classical.choice (hOut y)
  let coords := signedCoords p hp Trace
  have hCoord (y : Ya) (j : I) : ((out y).datum j).val = coords y.val j :=
    datum_eq_signedCoords p hp Trace y.val (out y).datum (out y).bulk (out y).boundary j
  run_tac liftM <| liveBoundary "CANONICAL_SIGNED_COORDINATES_IDENTIFIED"
  let allData : Ya →ₗ[ℝ] (I → P) :=
    { toFun := fun y => (out y).datum
      map_add' := by
        intro y z
        funext j
        apply Subtype.ext
        change ((out (y + z)).datum j).val = ((out y).datum j).val + ((out z).datum j).val
        rw [hCoord (y + z), hCoord y, hCoord z]
        exact congrFun (map_add coords y.val z.val) j
      map_smul' := by
        intro r y
        funext j
        apply Subtype.ext
        change ((out (r • y)).datum j).val = r • ((out y).datum j).val
        rw [hCoord (r • y), hCoord y]
        exact congrFun (map_smul coords r y.val) j }
  run_tac liftM <| liveBoundary "SIGNED_DATA_LINEAR"
  let liftValues : (I → LinearMap.ker avg.toLinearMap) →ₗ[ℝ] (I → H) :=
    LinearMap.pi (fun j => (LinearMap.ker avg.toLinearMap).subtype.comp (LinearMap.proj j))
  let observe : Ya →ₗ[ℝ] Lp C 2 μ :=
    (readHLinear 0).comp (liftValues.comp (lift.toLinearMap.comp allData))
  have hObserve (y : Ya) : lowerLp p hp (out y).solution.val.val.1 = observe y := by
    apply Lp.ext
    exact (lowerLp_read p hp (out y).solution.val.val.1).trans
      ((out y).value.trans ((readHLinear_ae 0 (fun j => (lift (out y).datum j).val)).symm))
  run_tac liftM <| liveBoundary "LINEAR_HILBERT_READ_IDENTIFIED"
  let first : Wa →ₗ[ℝ] U p :=
    (LinearMap.fst ℝ (U p) ((Fin 4 → U p) × (Fin 4 → Fin 4 → U p))).comp
      (W.subtype.comp Wa.subtype)
  let wRead : Wa →ₗ[ℝ] Lp C 2 μ := (lowerLp p hp).comp first
  have wInj : Function.Injective wRead := by
    intro a a' ha
    have h₀ : (a.val.val.1 : U p) = a'.val.val.1 :=
      lowerLp_injective (D := C) (ν := μ) p hp
        (show lowerLp p hp a.val.val.1 = lowerLp p hp a'.val.val.1 from ha)
    exact Subtype.ext (@hInj a.val a'.val h₀)
  let linearSolve : Ya →ₗ[ℝ] Wa :=
    linear_of_injective_read (fun y => (out y).solution) wRead wInj observe
      (fun y => hObserve y)
  run_tac liftM <| liveBoundary "SOLUTION_VALUES_LINEAR"
  let cap := 3 * (Module.finrank ℝ C : ℝ) * K
  have hBound (y : Ya) : ‖linearSolve y‖ ≤ cap * ‖y‖ := by
    change ‖(out y).solution.val.val‖ ≤ cap * ‖y.val‖
    exact (out y).bound
  have hContinuous : Continuous (fun y : Ya => linearSolve y) :=
    AddMonoidHomClass.continuous_of_bound linearSolve cap hBound
  let J : Ya →L[ℝ] Wa := ⟨linearSolve, hContinuous⟩
  have hJ (y : Ya) : J y = (out y).solution := rfl
  refine ⟨J, ?_, ?_⟩
  · intro y
    rw [hJ y]
    exact (out y).bound
  · intro y
    dsimp only
    rw [hJ y]
    exact ⟨(out y).lap, (out y).datum, (out y).bulk, (out y).boundary,
      (out y).value, (out y).grad, (out y).identity⟩

run_cmd recordBoundary "BOUNDED_ACTUAL_NEUMANN_MAP"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_adjoint_neumann_inverse_is_bounded_on_the_complete_coulomb_spaces :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ (p : ℝ) (hp₂ : 2 < p),
          let ep := ENNReal.ofReal p;
          letI : Fact (1 ≤ ep) := ⟨by
            have h : (1 : ℝ) ≤ p := by linarith
            simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    ∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))
:= by
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  run_tac liftM <| liveBoundary "B1094_FIRST_TELESCOPE_BEGIN"
  obtain ⟨hVol, H, avg, constant, trace, hWeak, hSmooth, hClosed, hFaithful, hAvg, hConst,
    hTrace, hCoercive, hTraceRead, P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve,
    hEstimate⟩ :=
    OriginalUnitBallNeumannInverseSuppliesActualAdjointCoulombData.same_unit_ball_neumann_inverse_solves_original_adjoint_coulomb_data
  run_tac liftM <| liveBoundary "B1094_FIRST_TELESCOPE_READ"
  refine ⟨hVol, H, avg, constant, trace, hWeak, hSmooth, hClosed, hFaithful, hAvg, hConst,
    hTrace, hCoercive, hTraceRead, P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, ?_⟩
  intro p hp
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ep_ge_one hp⟩
  intro ep dS surf N W₂
  run_tac liftM <| liveBoundary "B1094_EXPONENT_BRANCH_BEGIN"
  obtain ⟨K, hK, hSmoothEstimate, hRough, hLiftSupply⟩ := hEstimate p hp
  run_tac liftM <| liveBoundary "B1094_FIXED_ESTIMATE_READ"
  refine ⟨K, hK, hSmoothEstimate, hRough, ?_⟩
  intro C₀ I basis coord sumCoord VNorm VB
  obtain ⟨lift, hLift, hVector⟩ := hLiftSupply
  run_tac liftM <| liveBoundary "B1094_FIXED_ADJOINT_LIFT_READ"
  refine ⟨lift, hLift, hVector, ?_⟩
  intro B₀ B₁ gap U Jets Weak
  run_tac liftM <| liveBoundary "B1095_GRAPH_BEGIN"
  let target := Classical.choice (actual_target_graph p hp)
  run_tac liftM <| liveBoundary "B1096_GRAPH_BEGIN"
  let domain := Classical.choice (actual_domain_graph p hp)
  run_tac liftM <| liveBoundary "B1095_AND_B1096_FIELDS_READ"
  refine ⟨target.trace, domain.jets, target.carrier, ?_, target.closed, domain.closed,
    target.complete, domain.complete, domain.injective, target.defect, domain.average,
    domain.lap, target.defect_read, domain.average_read, domain.lap_read,
    target.compatible_closed, domain.mean_closed, target.compatible_complete, domain.mean_complete, ?_⟩
  · apply Set.ext
    intro a
    rw [domain.carrier]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun i ψ hs hc hSupp => h₁ i ψ ⟨hs, hc, hSupp⟩,
        fun i j ψ hs hc hSupp => h₂ i j ψ ⟨hs, hc, hSupp⟩⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun i ψ hψ => h₁ i ψ hψ.1 hψ.2.1 hψ.2.2,
        fun i j ψ hψ => h₂ i j ψ hψ.1 hψ.2.1 hψ.2.2⟩
  · exact bounded_solver avg trace lift p K hp hK hWeak hVector target.trace target.bound
      domain.jets domain.carrier domain.injective domain.norm_le target.defect domain.average
      domain.lap target.defect_read domain.average_read domain.lap_read

run_cmd recordBoundary "EXACT_ORIGINAL_COMPLETE_SOLVER_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
