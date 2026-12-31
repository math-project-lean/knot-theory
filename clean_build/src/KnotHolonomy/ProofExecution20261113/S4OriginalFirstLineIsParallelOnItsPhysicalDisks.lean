import KnotHolonomy.ProofExecution20261113.S4ActualCyclicConnectionLawSuppliesAxisCurvature
import KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature

noncomputable section
open Set Function Filter Manifold Module Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks

universe u

private abbrev Disk := EuclideanSpace ℝ (Fin 2)
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev C2 := ASDSectors.SU2Model

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B778:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_73965ee48b5a_B778_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def diskEmbedding : Disk →L[ℝ] E4 :=
  (show Disk →ₗ[ℝ] E4 from
    { toFun := fun z => !₂[z 0,z 1,0,0]
      map_add' := by
        intro z w
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro r z
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp }).toContinuousLinearMap

private theorem disk_is_on_axis (c : Bool) (z : Disk) :
    sphereMap c (diskEmbedding z) ∈ RoundS4CyclicGeometry.axis := by
  change (sigma c (diskEmbedding z)) 3 = 0 ∧ (sigma c (diskEmbedding z)) 4 = 0
  cases c with
  | false =>
    change 2 * diskEmbedding z (2 : Fin 4) / denominator (diskEmbedding z) = 0 ∧
      2 * diskEmbedding z (3 : Fin 4) / denominator (diskEmbedding z) = 0
    simp [diskEmbedding]
  | true =>
    change 2 * reflection (diskEmbedding z) (2 : Fin 4) / denominator (diskEmbedding z) = 0 ∧
      2 * reflection (diskEmbedding z) (3 : Fin 4) / denominator (diskEmbedding z) = 0
    simp [reflection, diskEmbedding]

run_cmd recordBoundary "EXACT_TWO_PHYSICAL_DISKS_AND_FIXED_AXIS"

private theorem matrixDerivative {D : Disk → KMat} {z w : Disk}
    (hD : DifferentiableAt ℝ D z) (u : C2) :
    fderiv ℝ (fun x => Matrix.toEuclideanLin (D x) u) z w =
      Matrix.toEuclideanLin (fderiv ℝ D z w) u := by
  let L : KMat →L[ℝ] C2 := (((((LinearMap.applyₗ (R := ℂ) (M := C2) (M₂ := C2) u) :
    (C2 →ₗ[ℂ] C2) →ₗ[ℂ] C2).comp
      (Matrix.toEuclideanLin : KMat ≃ₗ[ℂ] C2 →ₗ[ℂ] C2).toLinearMap).restrictScalars ℝ)).toContinuousLinearMap
  exact congrArg (fun T : Disk →L[ℝ] C2 => T w) (L.hasFDerivAt.comp z hD.hasFDerivAt).fderiv

private theorem matrixOfAction {G M H : KMat}
    (h : ∀ u : C2, Matrix.toEuclideanLin H u + Matrix.toEuclideanLin G (Matrix.toEuclideanLin M u) =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin G u)) :
    H = M * G - G * M := by
  apply (Matrix.toEuclideanLin : KMat ≃ₗ[ℂ] C2 →ₗ[ℂ] C2).injective
  ext u : 1
  have hmul (P Q : KMat) : Matrix.toEuclideanLin (P * Q) u =
      Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q u) := by
    change WithLp.toLp 2 ((P * Q) *ᵥ WithLp.ofLp u) =
      WithLp.toLp 2 (P *ᵥ (Q *ᵥ WithLp.ofLp u))
    rw [Matrix.mulVec_mulVec]
  rw [map_sub, LinearMap.sub_apply, hmul M G, hmul G M]
  exact eq_sub_of_add_eq (h u)
private theorem chartColumn_smoothAt (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (u₀ : C2) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x => Bundle.TotalSpace.mk' C2 x
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E a))
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' C2 x u₀) p := by
    rw [Bundle.contMDiffAt_section]
    exact contMDiffAt_const
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem constantChartGerm (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (u₀ : C2) :
    ∃ σ : (x : S4) → E.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
        (fun x => Bundle.TotalSpace.mk' C2 x (σ x)) ∧
      (∀ᶠ x in 𝓝 p, σ x = (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (e.open_baseSet.mem_nhds hp)
  let σ : (x : S4) → E.Fiber x := fun x => χ x • e.symmL ℂ x u₀
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · simpa [σ, e] using χ.contMDiffAt.smul_section (chartColumn_smoothAt E a x (hχ hx) u₀)
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hn : y ∉ support χ := fun hs => hy (subset_closure hs)
        simpa [Function.mem_support] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := C2)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [σ, hy, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [σ, hx, e]

private theorem chartCoordinates_smoothAt (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (x : S4) → E.Fiber x)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x => Bundle.TotalSpace.mk' C2 x (σ x)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, C2) ∞
      (fun x => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ x (σ x)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E a))
  have hpoint : (⟨p, σ p⟩ : TotalSpace C2 E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hs).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  exact e.continuousLinearMapAt_apply_of_mem ℂ hx (σ x)

private theorem mvfderiv_germ_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : S4} {f : S4 → Y} {a : Y} (he : f =ᶠ[𝓝 p] fun _ => a) :
    mvfderiv (𝓡 4) f p = 0 := by
  unfold mvfderiv
  rw [he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, Y)), mfderiv_const]
  simp

private theorem read_fixed_fibre_transport
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (a p pR : S4) (h : pR = p)
    (dR : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber pR) (D : KMat)
    (hD : ∀ w : E.Fiber p,
      Matrix.toEuclideanLin D ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p w) =
        (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ pR (dR w)) :
    let d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber p :=
      Eq.mp (congrArg (fun y : S4 => E.Fiber p ≃ₗᵢ[ℂ] E.Fiber y) h) dR
    ∀ w : E.Fiber p,
      Matrix.toEuclideanLin D ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p w) =
        (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (d w) := by
  subst pR
  exact hD

private theorem toEuclideanLin_one (w : C2) :
    Matrix.toEuclideanLin (1 : KMat) w = w := by
  change Matrix.toLpLin 2 2 (1 : KMat) w = w
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private theorem matrix_product_derivative {P S : Disk → KMat} {z : Disk} (v : Disk)
    (hP : DifferentiableAt ℝ P z) (hS : DifferentiableAt ℝ S z) :
    fderiv ℝ (fun x => P x * S x) z v =
      P z * fderiv ℝ S z v + fderiv ℝ P z v * S z := by
  let B : KMat →L[ℝ] KMat →L[ℝ] KMat := (LinearMap.mul ℝ KMat).toContinuousBilinearMap
  have h := ((B.hasFDerivAt.comp z hP.hasFDerivAt).clm_apply hS.hasFDerivAt).fderiv
  exact congrArg (fun L : Disk →L[ℝ] KMat => L v) h

run_cmd recordBoundary "FIXED_FIBRE_CAST_AND_MATRIX_PRODUCT_DIFFERENTIAL"

set_option linter.unusedTactic false in
theorem the_original_first_line_is_parallel_on_its_physical_disks :
let E2 := EuclideanSpace ℝ (Fin 2);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let emb := fun z : E2 => (!₂[z 0,z 1,0,0] : E4);
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (a : S4) (c : Bool),
  let q := fun z : E2 => sphereMap c (emb z);
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let col := fun (z : E2) (v : E2) => mfderiv 𝓘(ℝ, E2) (𝓡 4) q z v;
  let Γ := fun (z : E2) (v : E2) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q z) (col z v);
  let der := fun (h : E2 → K) (z v : E2) => fderiv ℝ h z v;
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
    let θgen := 2 * Real.pi / (ν : ℝ);
    let R := RoundS4CyclicGeometry.sphereRotate θgen;
    let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θgen : ℂ));
    let μ := Complex.exp (Complex.I * (ell : ℂ) * (θgen : ℂ));
    ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
      (O : Set E2) (D : E2 → K),
      IsOpen O →
      (∀ z ∈ O, q z ∈ chart.baseSet) →
      ContDiffOn ℝ ∞ D O →
      (∀ z ∈ O, ∀ w : E.Fiber (q z),
        Matrix.toEuclideanLin (D z) ((chart.continuousLinearMapAt ℂ (q z)) w) =
          (chart.continuousLinearMapAt ℂ (R (q z))) (lift (q z) w)) →
      ContMDiff (𝓡 4) (𝓡 4) ∞ R →
    (∀ (f : S4 → ℂ) (σ : (x : S4) → E.Fiber x),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun x => f x • σ x) p v =
          f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p) →
    (∀ (σ : (x : S4) → E.Fiber x),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
      ∃ τ : (x : S4) → E.Fiber x,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
        (∀ p : S4, τ (R p) = lift p (σ p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A σ p v)) →
    let P := fun z : E2 => (eigFirst - μ)⁻¹ • (D z - μ • (1 : K));
    let cov := fun (S : E2 → K) (z v : E2) => der S z v + Γ z v * S z;
    ContMDiff 𝓘(ℝ, E2) (𝓡 4) ∞ q ∧
    ∃ hFix : ∀ z : E2, q z ∈ RoundS4CyclicGeometry.axis ∧ R (q z) = q z,
      (∀ z : E2, ∀ v : E2,
        (⟨R (q z), mfderiv (𝓡 4) (𝓡 4) R (q z) (col z v)⟩ :
          TangentBundle (𝓡 4) S4) = ⟨q z, col z v⟩) ∧
      (∀ z ∈ O, ∀ w : E.Fiber (q z),
        let d : E.Fiber (q z) ≃ₗᵢ[ℂ] E.Fiber (q z) :=
          Eq.mp (congrArg (fun y : S4 => E.Fiber (q z) ≃ₗᵢ[ℂ] E.Fiber y) (hFix z).2)
            (lift (q z));
        let proj := (eigFirst - μ)⁻¹ • (d.toLinearEquiv.toLinearMap -
          μ • (LinearMap.id : E.Fiber (q z) →ₗ[ℂ] E.Fiber (q z)));
        Matrix.toEuclideanLin (P z) ((chart.continuousLinearMapAt ℂ (q z)) w) =
          (chart.continuousLinearMapAt ℂ (q z)) (proj w)) ∧
      ∀ z ∈ O, ∀ v : E2,
        der D z v = D z * Γ z v - Γ z v * D z ∧
        der P z v = P z * Γ z v - Γ z v * P z ∧
        ∀ S : E2 → K, DifferentiableAt ℝ S z →
          cov (fun x => P x * S x) z v = P z * cov S z v := by
  intro E2 K emb E A a c q chart col Γ der ν ell _hPos _hLt θgen R eigFirst μ lift O D
    hO hChart hD hLift hR hLeibniz hCovariance P cov
  have hq : ContMDiff 𝓘(ℝ, E2) (𝓡 4) ∞ q := by
    change ContMDiff 𝓘(ℝ, E2) (𝓡 4) ∞ (sphereMap c ∘ diskEmbedding)
    exact (sphereMap_smooth c ∞).comp diskEmbedding.contDiff.contMDiff
  let hFix (z : E2) : q z ∈ RoundS4CyclicGeometry.axis ∧ R (q z) = q z :=
    ⟨disk_is_on_axis c z, RoundS4CyclicGeometry.axis_fixed θgen _ (disk_is_on_axis c z)⟩
  have hRq : R ∘ q = q := funext fun z => (hFix z).2
  have hqAt (z : E2) : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 4) q z :=
    hq.contMDiffAt.mdifferentiableAt (by simp)
  have hPair (z v : E2) :
      (⟨R (q z), mfderiv (𝓡 4) (𝓡 4) R (q z) (col z v)⟩ :
        TangentBundle (𝓡 4) S4) = ⟨q z, col z v⟩ := by
    have hRd : MDifferentiableAt (𝓡 4) (𝓡 4) R (q z) :=
      hR.contMDiffAt.mdifferentiableAt (by simp)
    have h := tangentMap_comp_at (⟨z,v⟩ : TangentBundle 𝓘(ℝ, E2) E2) hRd (hqAt z)
    rw [hRq] at h
    exact h.symm
  run_tac do liftM (recordBoundary "ORIGINAL_TANGENT_MAP_FIXED_ON_ENTIRE_DISK")
  have hConn : ∀ z ∈ O, ∀ w : E2, der D z w = D z * Γ z w - Γ z w * D z := by
    intro z hz w
    let p := q z
    let v := col z w
    let pR := R p
    let vR := mfderiv (𝓡 4) (𝓡 4) R p v
    have hp : p ∈ chart.baseSet := hChart z hz
    have hpR : pR ∈ chart.baseSet := by
      change R (q z) ∈ chart.baseSet
      rw [(hFix z).2]
      exact hp
    have hqd := hqAt z
    have hRd : MDifferentiableAt (𝓡 4) (𝓡 4) R p := hR.contMDiffAt.mdifferentiableAt (by simp)
    have hGamma : S4FundamentalConnectionCoordinates.fundamentalGamma E A a pR vR = Γ z w :=
      congrArg (fun t : TangentBundle (𝓡 4) S4 =>
        S4FundamentalConnectionCoordinates.fundamentalGamma E A a t.proj t.snd) (hPair z w)
    have hTend : Tendsto q (𝓝 z) (𝓝 p) := hqd.continuousAt.tendsto
    apply matrixOfAction
    intro u₀
    obtain ⟨σ, hσ, hσgerm⟩ := constantChartGerm E a p hp u₀
    obtain ⟨τ, hτ, hτval, hτA⟩ := hCovariance σ hσ
    let coordσ : S4 → C2 := fun x => chart.continuousLinearMapAt ℂ x (σ x)
    let coordτ : S4 → C2 := fun x => chart.continuousLinearMapAt ℂ x (τ x)
    have hσcoord : coordσ =ᶠ[𝓝 p] fun _ => u₀ := by
      filter_upwards [hσgerm, chart.open_baseSet.mem_nhds hp] with x hx hxc
      change chart.continuousLinearMapAt ℂ x (σ x) = u₀
      rw [hx]
      exact chart.continuousLinearMapAt_symmL hxc u₀
    have hAσ : chart.continuousLinearMapAt ℂ p (A σ p v) = Matrix.toEuclideanLin (Γ z w) u₀ := by
      have h := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
        E A hLeibniz a chart.baseSet chart.open_baseSet (subset_refl _) σ hσ.contMDiffOn p hp v
      change chart.continuousLinearMapAt ℂ p (A σ p v) =
        mvfderiv (𝓡 4) coordσ p v + Matrix.toEuclideanLin (Γ z w) (coordσ p) at h
      rw [mvfderiv_germ_const hσcoord] at h
      simpa only [_root_.zero_apply, zero_add, hσcoord.self_of_nhds] using h
    have hτCoord : coordτ ∘ (R ∘ q) =ᶠ[𝓝 z] (fun x => Matrix.toEuclideanLin (D x) u₀) := by
      filter_upwards [hO.mem_nhds hz, hσcoord.comp_tendsto hTend] with x hx hσx
      change chart.continuousLinearMapAt ℂ (R (q x)) (τ (R (q x))) = _
      rw [hτval (q x)]
      exact (hLift x hx (σ (q x))).symm.trans (congrArg (Matrix.toEuclideanLin (D x)) hσx)
    have hτat : coordτ pR = Matrix.toEuclideanLin (D z) u₀ := hτCoord.self_of_nhds
    have hτdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ, C2) coordτ pR :=
      (chartCoordinates_smoothAt E a pR hpR τ hτ.contMDiffAt).mdifferentiableAt (by simp)
    have hChain : fderiv ℝ (coordτ ∘ (R ∘ q)) z w = mvfderiv (𝓡 4) coordτ pR vR := by
      have h := mvfderiv_comp_apply z hτdiff (hRd.comp z hqd) w
      rw [mvfderiv_eq_fderiv, mfderiv_comp z hRd hqd] at h
      exact h
    have hDAt : DifferentiableAt ℝ D z :=
      ((hD z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hτder : mvfderiv (𝓡 4) coordτ pR vR = Matrix.toEuclideanLin (der D z w) u₀ :=
      hChain.symm.trans ((congrArg (fun L : E2 →L[ℝ] C2 => L w) hτCoord.fderiv_eq).trans
        (matrixDerivative hDAt u₀))
    have hAτ : chart.continuousLinearMapAt ℂ pR (A τ pR vR) =
        Matrix.toEuclideanLin (der D z w) u₀ +
          Matrix.toEuclideanLin (Γ z w) (Matrix.toEuclideanLin (D z) u₀) := by
      have h := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
        E A hLeibniz a chart.baseSet chart.open_baseSet (subset_refl _) τ hτ.contMDiffOn pR hpR vR
      change chart.continuousLinearMapAt ℂ pR (A τ pR vR) =
        mvfderiv (𝓡 4) coordτ pR vR +
         Matrix.toEuclideanLin (S4FundamentalConnectionCoordinates.fundamentalGamma E A a pR vR) (coordτ pR) at h
      rwa [hτder, hGamma, hτat] at h
    have hA := hτA p v
    change A τ pR vR = lift p (A σ p v) at hA
    rw [← hAτ, hA]
    exact (hLift z hz (A σ p v)).symm.trans (congrArg (Matrix.toEuclideanLin (D z)) hAσ)
  run_tac do liftM (recordBoundary "ORIGINAL_B744_COVARIANCE_YIELDS_DISK_MATRIX_LAW")
  refine ⟨hq,hFix,hPair,?_,?_⟩
  · intro z hz w d proj
    have hRead : Matrix.toEuclideanLin (D z) (chart.continuousLinearMapAt ℂ (q z) w) =
        chart.continuousLinearMapAt ℂ (q z) (d w) :=
      read_fixed_fibre_transport E a (q z) (R (q z)) (hFix z).2 (lift (q z)) (D z) (hLift z hz) w
    change Matrix.toEuclideanLin ((eigFirst - μ)⁻¹ • (D z - μ • (1 : K)))
      (chart.continuousLinearMapAt ℂ (q z) w) =
      chart.continuousLinearMapAt ℂ (q z)
        ((eigFirst - μ)⁻¹ • (d w - μ • w))
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, toEuclideanLin_one, hRead]
  · run_tac do liftM (recordBoundary "B774_PROJECTOR_READS_SAME_TRANSPORTED_FIBRE")
    intro z hz v
    let α := (eigFirst - μ)⁻¹
    let G := Γ z v
    have hDAt : DifferentiableAt ℝ D z :=
      ((hD z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hShift : DifferentiableAt ℝ (fun x => D x - μ • (1 : K)) z :=
      hDAt.sub (differentiableAt_const (μ • (1 : K)))
    have hPAt : DifferentiableAt ℝ P z := hShift.const_smul α
    have hDerP : der P z v = α • der D z v := by
      change fderiv ℝ (α • (fun x => D x - μ • (1 : K))) z v = _
      rw [fderiv_const_smul hShift α, fderiv_sub_const, smul_apply]
    have hParallel : der P z v = P z * G - G * P z := by
      change der P z v = (α • (D z - μ • (1 : K))) * G - G * (α • (D z - μ • (1 : K)))
      rw [hDerP, hConn z hz v]
      change α • (D z * G - G * D z) = _
      have hShiftComm : (D z - μ • (1 : K)) * G - G * (D z - μ • (1 : K)) =
          D z * G - G * D z := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        abel
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hShiftComm]
    refine ⟨hConn z hz v,hParallel,?_⟩
    intro S hS
    have hProd : der (fun x => P x * S x) z v = P z * der S z v + der P z v * S z :=
      matrix_product_derivative v hPAt hS
    change der (fun x => P x * S x) z v + G * (P z * S z) = P z * (der S z v + G * S z)
    rw [hProd, hParallel, sub_mul, mul_add]
    simp only [mul_assoc]
    abel

run_cmd recordBoundary "PHYSICAL_DISK_CONNECTION_PRESERVES_FIRST_LINE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks
