import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure

universe u


open KnotHolonomy.ProofExecution20261113
open ContinuousLinearMap
open scoped Matrix Matrix.Norms.Elementwise

open private alternating₂ alternating₂_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private curvature_algebra from
  KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph

section MeasuredProducts

variable {X F G R : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

private def StrongLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (f : ℕ → X → F) (g : X → F) : Prop :=
  ∃ (a : ℕ → Lp F p μ) (b : Lp F p μ), Tendsto a atTop (𝓝 b) ∧
    (∀ n, (a n : X → F) =ᵐ[μ] f n) ∧ (b : X → F) =ᵐ[μ] g

omit [NormedSpace ℝ F] in
private theorem strongLp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f g : ℕ → X → F} {a b : X → F}
    (hf : StrongLp p μ f a) (hg : StrongLp p μ g b) :
    StrongLp p μ (fun n x => f n x - g n x) (fun x => a x - b x) := by
  obtain ⟨fn, f₀, hf, hfn, hf₀⟩ := hf
  obtain ⟨gn, g₀, hg, hgn, hg₀⟩ := hg
  exact ⟨fun n => fn n - gn n, f₀-g₀, hf.sub hg,
    fun n => (Lp.coeFn_sub (fn n) (gn n)).trans ((hfn n).sub (hgn n)),
    (Lp.coeFn_sub f₀ g₀).trans (hf₀.sub hg₀)⟩

omit [NormedSpace ℝ F] in
private theorem strongLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f g : ℕ → X → F} {a b : X → F}
    (hf : StrongLp p μ f a) (hg : StrongLp p μ g b) :
    StrongLp p μ (fun n x => f n x + g n x) (fun x => a x + b x) := by
  obtain ⟨fn, f₀, hf, hfn, hf₀⟩ := hf
  obtain ⟨gn, g₀, hg, hgn, hg₀⟩ := hg
  exact ⟨fun n => fn n + gn n, f₀+g₀, hf.add hg,
    fun n => (Lp.coeFn_add (fn n) (gn n)).trans ((hfn n).add (hgn n)),
    (Lp.coeFn_add f₀ g₀).trans (hf₀.add hg₀)⟩

set_option maxHeartbeats 330000 in
private def lpProduct {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] (μ : Measure X) (B : F →L[ℝ] G →L[ℝ] R) :
    Lp F p μ →L[ℝ] Lp G q μ →L[ℝ] Lp R r μ :=
  B.holderL μ p q r

set_option maxHeartbeats 330000 in
private theorem lpProduct_values {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] (μ : Measure X) (B : F →L[ℝ] G →L[ℝ] R)
    (u : Lp F p μ) (v : Lp G q μ) :
    (fun x => (lpProduct (r := r) μ B u v) x) =ᵐ[μ] (fun x => B (u x) (v x)) :=
  B.coeFn_holder u v

set_option maxHeartbeats 470000 in
private theorem strongLp_lift_bilinear {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {μ : Measure X} (B : F →L[ℝ] G →L[ℝ] R)
    (P : Lp F p μ →L[ℝ] Lp G q μ →L[ℝ] Lp R r μ)
    (hRead : ∀ (u : Lp F p μ) (v : Lp G q μ),
      (fun x => P u v x) =ᵐ[μ] fun x => B (u x) (v x))
    {f : ℕ → X → F} {g : ℕ → X → G} {a : X → F} {b : X → G}
    (hf : StrongLp p μ f a) (hg : StrongLp q μ g b) :
    StrongLp r μ (fun n x => B (f n x) (g n x)) (fun x => B (a x) (b x)) := by
  rcases hf with ⟨fn, f₀, hfn, hfa, ha⟩
  rcases hg with ⟨gn, g₀, hgn, hgb, hb⟩
  have hCont : Continuous (fun x : Lp F p μ × Lp G q μ => P x.1 x.2) := P.continuous₂
  have hLimit : Tendsto (fun n => P (fn n) (gn n)) atTop (𝓝 (P f₀ g₀)) :=
    (hCont.tendsto (f₀,g₀)).comp (hfn.prodMk_nhds hgn)
  have hCombine (u : Lp F p μ) (v : Lp G q μ) (s : X → F) (t : X → G)
      (hs : (u : X → F) =ᵐ[μ] s) (ht : (v : X → G) =ᵐ[μ] t) :
      (fun x => P u v x) =ᵐ[μ] fun x => B (s x) (t x) := by
    refine (hRead u v).trans ?_
    filter_upwards [hs, ht] with x hx hy
    exact congrArg₂ (fun i j => B i j) hx hy
  exact ⟨fun n => P (fn n) (gn n), P f₀ g₀, hLimit,
    fun n => hCombine (fn n) (gn n) (f n) (g n) (hfa n) (hgb n),
    hCombine f₀ g₀ a b ha hb⟩

set_option maxHeartbeats 330000 in
private theorem strongLp_bilinear {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] {μ : Measure X} (B : F →L[ℝ] G →L[ℝ] R)
    {f : ℕ → X → F} {g : ℕ → X → G} {a : X → F} {b : X → G}
    (hf : StrongLp p μ f a) (hg : StrongLp q μ g b) :
    StrongLp r μ (fun n x => B (f n x) (g n x)) (fun x => B (a x) (b x)) :=
  strongLp_lift_bilinear B (lpProduct μ B) (lpProduct_values μ B) hf hg

omit [NormedSpace ℝ F] in
private theorem strongLp_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f : ℕ → X → F} {g : X → F} (h : StrongLp p μ f g) :
    MemLp g p μ := by
  obtain ⟨_, b, _, _, hb⟩ := h
  exact (Lp.memLp b).ae_eq hb

private theorem strongLp_pairing {μ : Measure X} [CompleteSpace F] [Fact (1 ≤ (1 : ℝ≥0∞))]
    {f : ℕ → X → F} {a : X → F} (hf : StrongLp 1 μ f a)
    {v : X → ℝ} (hv : MemLp v ∞ μ) :
    Tendsto (fun n => ∫ x, v x • f n x ∂μ) atTop (𝓝 (∫ x, v x • a x ∂μ)) := by
  obtain ⟨fn, f₀, hf, hfn, hf₀⟩ := hf
  let v₀ := hv.toLp v
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
  let P := (B.lpPairing μ 1 ∞).flip v₀
  have hIntegral (f₁ : Lp F 1 μ) (f₂ : X → F) (h : (f₁ : X → F) =ᵐ[μ] f₂) :
      P f₁ = ∫ x, v x • f₂ x ∂μ := by
    change B.lpPairing μ 1 ∞ f₁ v₀ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [h, hv.coeFn_toLp] with x hx htest
    exact congrArg₂ (fun t u => t • u) htest hx
  have hLim := (P.continuous.tendsto _).comp hf
  simpa only [Function.comp_def, hIntegral f₀ a hf₀, fun n => hIntegral (fn n) (f n) (hfn n)] using hLim

private theorem strongTwo_to_one {μ : Measure X} [IsFiniteMeasure μ]
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (1 : ℝ≥0∞))]
    {f : ℕ → X → F} {g : X → F} (h : StrongLp 2 μ f g) : StrongLp 1 μ f g := by
  let unit : X → ℝ := fun _ => 1
  have hm : MemLp unit 2 μ := memLp_const 1
  have hU : StrongLp 2 μ (fun _ => unit) unit :=
    ⟨fun _ => hm.toLp unit, hm.toLp unit, tendsto_const_nhds,
      fun _ => hm.coeFn_toLp, hm.coeFn_toLp⟩
  simpa only [unit, lsmul_apply, one_smul] using
    strongLp_bilinear (r := 1) (ContinuousLinearMap.lsmul ℝ ℝ (E := F)) hU h

end MeasuredProducts

section ResidualCancellation

/-- The antisymmetric derivative of the two smooth residual rows is all that
is needed. The mixed gauge derivative can be canceled before taking limits. -/
private theorem curvature_of_vanishing_alternating_residual
    {R : Type*} [Ring R] (u ai aj bi bj gi gj daj dai dbj dbi : R)
    (hi : bi * u + gi = u * ai) (hj : bj * u + gj = u * aj)
    (hAlt : (dbj * u + bj * gi - (gi * aj + u * daj)) -
      (dbi * u + bi * gj - (gj * ai + u * dai)) = 0) :
    (dbj - dbi + bi * bj - bj * bi) * u = u * (daj - dai + ai * aj - aj * ai) := by
  let s := gi * aj + u * daj - (dbj * u + bj * gi)
  have h₁ : dbj * u + bj * gi = gi * aj + u * daj - s := by simp only [s, sub_sub_cancel]
  have h₂ : dbi * u + bi * gj = gj * ai + u * dai - s := by
    have hEq := sub_eq_zero.mp hAlt
    calc
      _ = (dbi * u + bi * gj - (gj * ai + u * dai)) + (gj * ai + u * dai) := by abel
      _ = (dbj * u + bj * gi - (gi * aj + u * daj)) + (gj * ai + u * dai) :=
        congrArg (fun x => x + (gj * ai + u * dai)) hEq.symm
      _ = _ := by dsimp only [s]; abel
  exact curvature_algebra u ai aj bi bj gi gj daj dai dbj dbi s
    (eq_sub_of_add_eq hi) (eq_sub_of_add_eq hj) h₁ h₂

end ResidualCancellation


section FixedChartResidual

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private abbrev directional (i : Fin 4) (f : Model 4 → R) : Model 4 → R :=
  fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)

omit [CompleteSpace R] in
private theorem directional_smooth {U : Set (Model 4)} (hU : IsOpen U)
    {f : Model 4 → R} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (directional i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

omit [CompleteSpace R] in
private theorem directional_commute {U : Set (Model 4)} (hU : IsOpen U)
    {f : Model 4 → R} (hf : ContDiffOn ℝ ∞ f U) {z : Model 4} (hz : z ∈ U) (i j : Fin 4) :
    directional i (directional j f) z = directional j (directional i f) z := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hF : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hD (k l : Fin 4) : directional k (directional l f) z =
      fderiv ℝ (fderiv ℝ f) z (e k) (e l) := by
    unfold directional
    rw [fderiv_clm_apply hF (differentiableAt_const (e l))]
    simp [e]
  rw [hD, hD]
  exact ((hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq _ _

omit [CompleteSpace R] in
private theorem directional_mul {f g : Model 4 → R} {z : Model 4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional i (fun t => f t * g t) z =
      directional i f z * g z + f z * directional i g z := by
  unfold directional
  rw [fderiv_fun_mul' hf hg]
  change f z * fderiv ℝ g z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i) * g z = _
  exact add_comm _ _

omit [CompleteSpace R] in
private theorem test_smul_integrable {C : Set (Model 4)} (hC : IsCompact C)
    {f : Model 4 → R} {v : Model 4 → ℝ}
    (hf : ContinuousOn f C) (hv : ContinuousOn v C) (hvs : tsupport v ⊆ C) :
    Integrable (fun z => v z • f z) := by
  apply ((hv.smul hf).integrableOn_compact hC).integrable_of_forall_notMem_eq_zero
  intro z hz
  change v z • f z = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hvs h)), zero_smul]

omit [CompleteSpace R] in
private theorem compact_smooth_test {U : Set (Model 4)} (hU : IsOpen U)
    {f : Model 4 → R} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4)
    (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    Integrable (fun z => test z • directional i f z) ∧
      (∫ z, test z • directional i f z) = -(∫ z, directional i test z • f z) := by
  let C := tsupport test
  have hD := directional_smooth hU hf i
  have htD : Continuous (directional i test) :=
    ((ht.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
  have hds : tsupport (directional i test) ⊆ C := tsupport_fderiv_apply_subset ℝ _
  have hi : Integrable (fun z => test z • directional i f z) :=
    test_smul_integrable hc (hD.continuousOn.mono hs) ht.continuous.continuousOn Subset.rfl
  have hj : Integrable (fun z => directional i test z • f z) :=
    test_smul_integrable hc (hf.continuousOn.mono hs) htD.continuousOn hds
  have hk : Integrable (fun z => test z • f z) :=
    test_smul_integrable hc (hf.continuousOn.mono hs) ht.continuous.continuousOn Subset.rfl
  exact ⟨hi, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hj hi hk
    (fun z _ => ht.differentiable (by simp) z)
    (fun z hz => ((hf z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp))⟩

private theorem strong_supported_test_limit {C : Set (Model 4)} (hC : IsCompact C)
    {f : ℕ → Model 4 → R} {a : Model 4 → R}
    [Fact (1 ≤ (1 : ℝ≥0∞))] (hf : StrongLp 1 (volume.restrict C) f a)
    {v : Model 4 → ℝ} (hv : Continuous v) (hs : tsupport v ⊆ C) :
    Tendsto (fun n => ∫ z, v z • f n z) atTop (𝓝 (∫ z, v z • a z)) := by
  obtain ⟨M, hM⟩ := hC.bddAbove_image hv.norm.continuousOn
  have hTop : MemLp v ∞ (volume.restrict C) := by
    apply memLp_top_of_bound hv.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with z hz
    exact hM ⟨z,hz,rfl⟩
  have hLim := strongLp_pairing hf hTop
  have hRes (F : Model 4 → R) : (∫ z, v z • F z ∂(volume.restrict C)) = ∫ z, v z • F z := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      by rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), zero_smul]
  simpa only [hRes] using hLim

private structure LocalFirstApproximation (U : Set (Model 4)) [Fact (1 ≤ (2 : ℝ≥0∞))]
    (f : Model 4 → R) (df : Fin 4 → Model 4 → R) where
  smooth : ℕ → Model 4 → R
  smoothOn : ∀ n, ContDiffOn ℝ ∞ (smooth n) U
  values : ∀ (C : Set (Model 4)), IsCompact C → C ⊆ U → StrongLp 2 (volume.restrict C) smooth f
  first : ∀ i (C : Set (Model 4)), IsCompact C → C ⊆ U →
    StrongLp 2 (volume.restrict C) (fun n => directional i (smooth n)) (df i)

set_option maxHeartbeats 4000000 in
private theorem fixed_chart_weak_cartan_covariance
    (O : Set (Model 4)) (hO : IsOpen O)
    (A B : Fin 4 → Model 4 → R) (U : Model 4 → R)
    (DA DB : Fin 4 → Fin 4 → Model 4 → R) (DU : Fin 4 → Model 4 → R)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (1 : ℝ≥0∞))]
    (a : ∀ j, LocalFirstApproximation O (A j) (fun i => DA i j))
    (b : ∀ j, LocalFirstApproximation O (B j) (fun i => DB i j))
    (u : LocalFirstApproximation O U DU)
    (hInter : ∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
      B i z * U z + DU i z = U z * A i z)
    (i j : Fin 4) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
      (DB i j z - DB j i z + B i z * B j z - B j z * B i z) * U z =
        U z * (DA i j z - DA j i z + A i z * A j z - A j z * A i z) := by
  let residual (k : Fin 4) (z : Model 4) :=
    B k z * U z + DU k z - U z * A k z
  let residualN (k : Fin 4) (n : ℕ) (z : Model 4) :=
    (b k).smooth n z * u.smooth n z + directional k (u.smooth n) z - u.smooth n z * (a k).smooth n z
  let row (k l : Fin 4) (z : Model 4) :=
    DB k l z * U z + B l z * DU k z - (DU k z * A l z + U z * DA k l z)
  let rowN (k l : Fin 4) (n : ℕ) (z : Model 4) :=
    directional k ((b l).smooth n) z * u.smooth n z + (b l).smooth n z * directional k (u.smooth n) z -
      (directional k (u.smooth n) z * (a l).smooth n z + u.smooth n z * directional k ((a l).smooth n) z)
  let difference := fun z => row i j z - row j i z
  let differenceN := fun n z => rowN i j n z - rowN j i n z
  have hResSmooth (k : Fin 4) (n : ℕ) : ContDiffOn ℝ ∞ (residualN k n) O :=
    ((((b k).smoothOn n).mul (u.smoothOn n)).add (directional_smooth hO (u.smoothOn n) k)).sub
      ((u.smoothOn n).mul ((a k).smoothOn n))
  have hSmoothIdentity (k l : Fin 4) (n : ℕ) {z : Model 4} (hz : z ∈ O) :
      directional k (residualN l n) z = rowN k l n z + directional k (directional l (u.smooth n)) z := by
    have hd (f : Model 4 → R) (hf : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f z :=
      ((hf z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have ha := hd _ ((a l).smoothOn n)
    have hb := hd _ ((b l).smoothOn n)
    have hu := hd _ (u.smoothOn n)
    have hdu := hd _ (directional_smooth hO (u.smoothOn n) l)
    let F := fun t => (b l).smooth n t * u.smooth n t
    let G := fun t => u.smooth n t * (a l).smooth n t
    let D := directional l (u.smooth n)
    let v := EuclideanSpace.basisFun (Fin 4) ℝ k
    have hF : DifferentiableAt ℝ F z := hb.mul hu
    have hG : DifferentiableAt ℝ G z := hu.mul ha
    have hD : DifferentiableAt ℝ D z := hdu
    have hFD : DifferentiableAt ℝ (fun t => F t + D t) z := hF.add hD
    have hsub : directional k (fun t => F t + D t - G t) z =
        directional k (fun t => F t + D t) z - directional k G z :=
      congrArg (fun L : Model 4 →L[ℝ] R => L v) (fderiv_fun_sub hFD hG)
    have hadd : directional k (fun t => F t + D t) z =
        directional k F z + directional k D z :=
      congrArg (fun L : Model 4 →L[ℝ] R => L v) (fderiv_fun_add hF hD)
    change directional k (fun t => F t + D t - G t) z = _
    rw [hsub, hadd, show directional k F z = _ from directional_mul k hb hu,
      show directional k G z = _ from directional_mul k hu ha]
    dsimp only [rowN, D]
    abel
  have hDerivativeDifference (n : ℕ) {z : Model 4} (hz : z ∈ O) :
      differenceN n z = directional i (residualN j n) z - directional j (residualN i n) z := by
    change rowN i j n z - rowN j i n z = _
    rw [hSmoothIdentity i j n hz, hSmoothIdentity j i n hz,
      directional_commute hO (u.smoothOn n) hz i j]
    abel
  let M := ContinuousLinearMap.mul ℝ R
  have hStrongDifference (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) :
      StrongLp 1 (volume.restrict C) differenceN difference := by
    have hRows (k l : Fin 4) : StrongLp 1 (volume.restrict C) (rowN k l) (row k l) := by
      refine strongLp_sub (strongLp_add ?_ ?_) (strongLp_add ?_ ?_)
      · exact strongLp_bilinear (p := 2) (q := 2) (r := 1) M ((b l).first k C hC hCO) (u.values C hC hCO)
      · exact strongLp_bilinear (p := 2) (q := 2) (r := 1) M ((b l).values C hC hCO) (u.first k C hC hCO)
      · exact strongLp_bilinear (p := 2) (q := 2) (r := 1) M (u.first k C hC hCO) ((a l).values C hC hCO)
      · exact strongLp_bilinear (p := 2) (q := 2) (r := 1) M (u.values C hC hCO) ((a l).first k C hC hCO)
    exact strongLp_sub (hRows i j) (hRows j i)
  have hStrongResidual (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) (k : Fin 4) :
      StrongLp 1 (volume.restrict C) (residualN k) (residual k) := by
    let _ : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
    exact strongLp_sub
      (strongLp_add (strongLp_bilinear (p := 2) (q := 2) (r := 1) M ((b k).values C hC hCO) (u.values C hC hCO))
        (strongTwo_to_one (u.first k C hC hCO)))
      (strongLp_bilinear (p := 2) (q := 2) (r := 1) M (u.values C hC hCO) ((a k).values C hC hCO))
  have hLoc : LocallyIntegrableOn difference O (volume : Measure (Model 4)) := by
    apply (locallyIntegrableOn_iff hO.isLocallyClosed).mpr
    intro C hCO hC
    exact memLp_one_iff_integrable.mp (strongLp_mem (hStrongDifference C hC hCO))
  have hZero : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → difference z = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro test ht hc hs
    let C := tsupport test
    let dt (k : Fin 4) := directional k test
    have hC : IsCompact C := hc
    have hdCont (k : Fin 4) : Continuous (dt k) :=
      ((ht.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
    have hdSupp (k : Fin 4) : tsupport (dt k) ⊆ C := tsupport_fderiv_apply_subset ℝ _
    have hd (k l : Fin 4) :
        Tendsto (fun n => ∫ z, dt k z • residualN l n z) atTop (𝓝 0) := by
      have hT := strong_supported_test_limit hC (hStrongResidual C hC hs l) (hdCont k) (hdSupp k)
      have hNull : (∫ z, dt k z • residual l z) = 0 := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C)
          (f := fun z => dt k z • residual l z)
          (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hdSupp k h)), zero_smul])]
        have hEq : (fun z => dt k z • residual l z) =ᵐ[volume.restrict C] (fun _ => 0) := by
          filter_upwards [ae_restrict_of_ae (hInter l), ae_restrict_mem hC.measurableSet] with z hz hzC
          change dt k z • (B l z * U z + DU l z - U z * A l z) = 0
          rw [hz (hs hzC), sub_self, smul_zero]
        rw [integral_congr_ae hEq, integral_zero]
      rwa [hNull] at hT
    have hEq (n : ℕ) : (∫ z, test z • differenceN n z) =
        -(∫ z, dt i z • residualN j n z) - (-(∫ z, dt j z • residualN i n z)) := by
      have hI := compact_smooth_test hO (hResSmooth j n) i test ht hc hs
      have hJ := compact_smooth_test hO (hResSmooth i n) j test ht hc hs
      calc
        _ = ∫ z, test z • directional i (residualN j n) z - test z • directional j (residualN i n) z := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro z
          change test z • differenceN n z =
            test z • directional i (residualN j n) z - test z • directional j (residualN i n) z
          by_cases hz : z ∈ O
          · rw [hDerivativeDifference n hz, smul_sub]
          · have ht0 := image_eq_zero_of_notMem_tsupport (f := test) (fun h => hz (hs h))
            simp only [ht0, zero_smul, sub_self]
        _ = _ := by rw [integral_sub hI.1 hJ.1, hI.2, hJ.2]
    have hLim := strong_supported_test_limit hC (hStrongDifference C hC hs) ht.continuous Subset.rfl
    have hToZero : Tendsto (fun n => ∫ z, test z • differenceN n z) atTop (𝓝 0) := by
      simpa only [hEq, neg_zero, sub_zero] using (hd i j).neg.sub (hd j i).neg
    exact tendsto_nhds_unique hLim hToZero
  filter_upwards [hZero, hInter i, hInter j] with z hz hi hj hzO
  exact curvature_of_vanishing_alternating_residual (U z) (A i z) (A j z) (B i z) (B j z)
    (DU i z) (DU j z) (DA i j z) (DA j i z) (DB i j z) (DB j i z)
      (hi hzO) (hj hzO) (hz hzO)

end FixedChartResidual

private def expectedFixedCartanType : Prop :=
  let L := ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model;
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩;
  let Strong (C : Set (Model 4)) (f : ℕ → Model 4 → L) (f₀ : Model 4 → L) :=
    let μC := (volume : Measure (Model 4)).restrict C;
    ∃ (v : ℕ → Lp L 2 μC) (v₀ : Lp L 2 μC),
      Tendsto v atTop (𝓝 v₀) ∧ (∀ n, (v n : Model 4 → L) =ᵐ[μC] f n) ∧
      (v₀ : Model 4 → L) =ᵐ[μC] f₀;
  let Δ (i : Fin 4) (f : Model 4 → L) (z : Model 4) :=
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i);
  let Approx (O : Set (Model 4)) (f : Model 4 → L) (df : Fin 4 → Model 4 → L) :=
    ∃ s : ℕ → Model 4 → L,
      (∀ n, ContDiffOn ℝ ∞ (s n) O) ∧
      (∀ C : Set (Model 4), IsCompact C → C ⊆ O → Strong C s f) ∧
      ∀ i : Fin 4, ∀ C : Set (Model 4), IsCompact C → C ⊆ O →
        Strong C (fun n => Δ i (s n)) (df i);
  ∀ (O : Set (Model 4)), IsOpen O →
    ∀ (A B : Fin 4 → Model 4 → L) (U : Model 4 → L)
      (DA DB : Fin 4 → Fin 4 → Model 4 → L) (DU : Fin 4 → Model 4 → L),
      (∀ j, Approx O (A j) (fun i => DA i j)) →
      (∀ j, Approx O (B j) (fun i => DB i j)) →
      Approx O U DU →
      (∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
        B i z * U z + DU i z = U z * A i z) →
      ∀ i j, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
        (DB i j z - DB j i z + B i z * B j z - B j z * B i z) * U z =
          U z * (DA i j z - DA j i z + A i z * A j z - A j z * A i z)

theorem the_same_ordinary_weak_cartan_rows_transform_under_the_fixed_gauge :
    expectedFixedCartanType := by
  classical
  let L := ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  intro O hO A B U DA DB DU hA hB hU hInter i j
  let Approx (C : Set (Model 4)) (f : Model 4 → L) (df : Fin 4 → Model 4 → L) :=
    ∃ s : ℕ → Model 4 → L,
      (∀ n, ContDiffOn ℝ ∞ (s n) C) ∧
      (∀ K : Set (Model 4), IsCompact K → K ⊆ C → StrongLp 2 (volume.restrict K) s f) ∧
      ∀ i : Fin 4, ∀ K : Set (Model 4), IsCompact K → K ⊆ C →
        StrongLp 2 (volume.restrict K) (fun n => directional i (s n)) (df i)
  let pack {f : Model 4 → L} {df : Fin 4 → Model 4 → L}
      (h : Approx O f df) : LocalFirstApproximation O f df :=
    ⟨Classical.choose h, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  exact fixed_chart_weak_cartan_covariance O hO A B U DA DB DU
    (fun j => pack (hA j)) (fun j => pack (hB j)) (pack hU) hInter i j

section PointCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

omit [FiniteDimensional ℂ V] in
private theorem commutator_mem_adjoint (x y : ASDAdjoint.AdjointFiber V) :
    (ASDAdjoint.AdjointFiber.toEnd V x * ASDAdjoint.AdjointFiber.toEnd V y -
      ASDAdjoint.AdjointFiber.toEnd V y * ASDAdjoint.AdjointFiber.toEnd V x :
      ASDAdjoint.FrobeniusEnd V) ∈ ASDAdjoint.adjointSubmodule V := by
  let X := ASDAdjoint.AdjointFiber.toEnd V x
  let Y := ASDAdjoint.AdjointFiber.toEnd V y
  have hx : X.adjoint = -X := x.property.1
  have hy : Y.adjoint = -Y := y.property.1
  refine ⟨?_, ?_⟩
  · change (X * Y - Y * X).adjoint = -(X * Y - Y * X)
    change star (X * Y - Y * X) = -(X * Y - Y * X)
    rw [star_sub, star_mul, star_mul]
    change Y.adjoint * X.adjoint - X.adjoint * Y.adjoint = _
    rw [hx, hy, neg_mul_neg, neg_mul_neg, neg_sub]
  · change LinearMap.trace ℂ V (X * Y - Y * X).toLinearMap = 0
    change LinearMap.trace ℂ V (X.toLinearMap * Y.toLinearMap - Y.toLinearMap * X.toLinearMap) = 0
    rw [map_sub, LinearMap.trace_mul_comm ℂ X.toLinearMap Y.toLinearMap, sub_self]

private def literalCommutator (x y : ASDAdjoint.AdjointFiber V) : ASDAdjoint.AdjointFiber V :=
  ⟨_, commutator_mem_adjoint x y⟩

omit [FiniteDimensional ℂ V] in
@[simp] private theorem literalCommutator_value (x y : ASDAdjoint.AdjointFiber V) :
    ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x y) =
      ASDAdjoint.AdjointFiber.toEnd V x * ASDAdjoint.AdjointFiber.toEnd V y -
      ASDAdjoint.AdjointFiber.toEnd V y * ASDAdjoint.AdjointFiber.toEnd V x := rfl

private def literalCommutatorLinear :
    ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V := by
  let K := ASDAdjoint.AdjointFiber V
  let b (x : K) : K →L[ℝ] K := LinearMap.toContinuousLinearMap
    { toFun := literalCommutator x
      map_add' := fun y z => by
        apply Subtype.ext
        change ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x (y+z)) =
          ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x y) +
            ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x z)
        simp only [literalCommutator_value, show ∀ y z : K,
          ASDAdjoint.AdjointFiber.toEnd V (y+z) =
            ASDAdjoint.AdjointFiber.toEnd V y + ASDAdjoint.AdjointFiber.toEnd V z from fun _ _ => rfl,
          mul_add, add_mul]
        abel
      map_smul' := fun r y => by
        apply Subtype.ext
        change ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x (r • y)) =
          r • ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x y)
        simp only [literalCommutator_value, show ∀ (r : ℝ) (y : K),
          ASDAdjoint.AdjointFiber.toEnd V (r • y) = r • ASDAdjoint.AdjointFiber.toEnd V y
            from fun _ _ => rfl, smul_mul_assoc, mul_smul_comm, smul_sub] }
  exact LinearMap.toContinuousLinearMap
    { toFun := b
      map_add' := fun x y => by
        ext z : 1
        apply Subtype.ext
        change ASDAdjoint.AdjointFiber.toEnd V (literalCommutator (x+y) z) =
          ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x z) +
            ASDAdjoint.AdjointFiber.toEnd V (literalCommutator y z)
        simp only [literalCommutator_value, show ∀ x y : K,
          ASDAdjoint.AdjointFiber.toEnd V (x+y) =
            ASDAdjoint.AdjointFiber.toEnd V x + ASDAdjoint.AdjointFiber.toEnd V y from fun _ _ => rfl,
          add_mul, mul_add]
        abel
      map_smul' := fun r x => by
        ext z : 1
        apply Subtype.ext
        change ASDAdjoint.AdjointFiber.toEnd V (literalCommutator (r • x) z) =
          r • ASDAdjoint.AdjointFiber.toEnd V (literalCommutator x z)
        simp only [literalCommutator_value, show ∀ (r : ℝ) (x : K),
          ASDAdjoint.AdjointFiber.toEnd V (r • x) = r • ASDAdjoint.AdjointFiber.toEnd V x
            from fun _ _ => rfl, smul_mul_assoc, mul_smul_comm, smul_sub] }

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

private theorem curry1_apply_vector (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V) (v : T) :
    continuousMultilinearCurryFin1 ℝ T (ASDAdjoint.AdjointFiber V) a v = a ![v] := by
  rw [continuousMultilinearCurryFin1_apply]
  congr 1
  funext i
  fin_cases i
  rfl

private def curvatureBilinear (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (da : T [×2]→L[ℝ] ASDAdjoint.AdjointFiber V) :
    T →L[ℝ] T →L[ℝ] ASDAdjoint.AdjointFiber V :=
  let I := ASDAdjoint.AdjointFiber V
  let c := continuousMultilinearCurryFin1 ℝ T I
  let A := c a
  let D := c.toContinuousLinearEquiv.toContinuousLinearMap.comp da.curryLeft
  D - D.flip + ((compL ℝ T I I).flip A).comp (literalCommutatorLinear.comp A)

private theorem curvatureBilinear_value (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (da : T [×2]→L[ℝ] ASDAdjoint.AdjointFiber V) (v w : T) :
    curvatureBilinear a da v w = da ![v,w] - da ![w,v] +
      literalCommutator (a ![v]) (a ![w]) := by
  have hD (r s : T) :
      (continuousMultilinearCurryFin1 ℝ T (ASDAdjoint.AdjointFiber V)) (da.curryLeft r) s =
        da ![r,s] := by
    rw [curry1_apply_vector, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
  simp only [curvatureBilinear, add_apply, sub_apply, flip_apply, ContinuousLinearMap.comp_apply,
    compL_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe, hD]
  change da ![v,w] - da ![w,v] +
    literalCommutator
      ((continuousMultilinearCurryFin1 ℝ T (ASDAdjoint.AdjointFiber V)) a v)
      ((continuousMultilinearCurryFin1 ℝ T (ASDAdjoint.AdjointFiber V)) a w) = _
  rw [curry1_apply_vector, curry1_apply_vector]

private theorem curvatureBilinear_diag (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (da : T [×2]→L[ℝ] ASDAdjoint.AdjointFiber V) (v : T) :
    curvatureBilinear a da v v = 0 := by
  rw [curvatureBilinear_value, sub_self, zero_add]
  apply Subtype.ext
  exact sub_self _

private def curvatureAt (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (da : T [×2]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (R : T [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V) :
    T [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V :=
  R + alternating₂ (curvatureBilinear a da) (curvatureBilinear_diag a da)

private theorem curvatureAt_action (a : T [×1]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (da : T [×2]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (R : T [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V) (v w : T) (z : V) :
    ASDAdjoint.AdjointFiber.toEnd V (curvatureAt a da R ![v,w]) z =
      ASDAdjoint.AdjointFiber.toEnd V (R ![v,w]) z +
      ASDAdjoint.AdjointFiber.toEnd V (da ![v,w] - da ![w,v]) z +
      ASDAdjoint.AdjointFiber.toEnd V (a ![v]) (ASDAdjoint.AdjointFiber.toEnd V (a ![w]) z) -
      ASDAdjoint.AdjointFiber.toEnd V (a ![w]) (ASDAdjoint.AdjointFiber.toEnd V (a ![v]) z) := by
  simp only [curvatureAt, ContinuousAlternatingMap.add_apply, alternating₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, curvatureBilinear_value]
  change ASDAdjoint.AdjointFiber.toEnd V (R ![v,w]) z +
      (ASDAdjoint.AdjointFiber.toEnd V (da ![v,w] - da ![w,v]) z +
        ASDAdjoint.AdjointFiber.toEnd V (literalCommutator (a ![v]) (a ![w])) z) = _
  simp only [literalCommutator_value, sub_apply, mul_apply_eq_comp]
  abel

end PointCurvature

section HodgeNaturality

variable {K : Representative} {disk : ImmersedDisk K} {Geom : Completion.Geometry disk}

set_option linter.style.haveILetI false in
private theorem same_hodge_evaluation
    (g : ASDGeometry.Metric Geom) (q : ASDGeometry.Complement Geom)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    letI := Geom.ambientCharts
    let T := TangentSpace (𝓡 4) q
    ∀ (A B : T [⋀^Fin 2]→L[ℝ] X) (L M : X →L[ℝ] Y),
      (∀ (v w : T), L (B ![v,w]) = M (A ![v,w])) →
      ∀ v w : T, L (((1 / 2 : ℝ) • (B + ASDGeometry.hodgeAt Geom g q B)) ![v,w]) =
        M (((1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt Geom g q A)) ![v,w]) := by
  classical
  letI := Geom.ambientCharts
  intro T A B L M h v w
  have hRaised (i j : Fin 4) :
      L (ASDGeometry.raisedCoefficient Geom g q B i j) =
        M (ASDGeometry.raisedCoefficient Geom g q A i j) := by
    simp only [ASDGeometry.raisedCoefficient, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    exact h (ASDGeometry.tangentFrame Geom q k) (ASDGeometry.tangentFrame Geom q l)
  have hForm : L (ASDGeometry.hodgeAt Geom g q B ![v,w]) =
      M (ASDGeometry.hodgeAt Geom g q A ![v,w]) := by
    rw [ASDGeometry.hodgeAt, ASDGeometry.hodgeAt]
    rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [ContinuousAlternatingMap.smulRight_apply, map_smul, hRaised]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, map_smul, map_add, h]
  exact congrArg (fun x : Y => (1 / 2 : ℝ) • (M (A ![v,w]) + x)) hForm

private theorem end_evaluation_vanish_iff
    {V T : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] [AddCommMonoid T] [Module ℝ T] [TopologicalSpace T]
    (A : T [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V) :
    A = 0 ↔ ∀ (v w : T) (s : V), ASDAdjoint.AdjointFiber.toEnd V (A ![v,w]) s = 0 := by
  constructor
  · rintro rfl v w s
    rfl
  · intro h
    apply ContinuousAlternatingMap.ext
    intro v
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    have hV : ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> rfl
    change ASDAdjoint.AdjointFiber.toEnd V (A v) s = 0
    simpa only [hV] using h (v 0) (v 1) s

end HodgeNaturality

private def adjointEvaluation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (s : V) : ASDAdjoint.AdjointFiber V →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V s) ∘L ASDAdjoint.AdjointFiber.realEndInclusion V

section NativeChartGluing

open CovariantSobolev

open private frameSet_open frameSet_self from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

open private originalActualTangentChartBasis originalActualTangentChartBasis_value
  from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

set_option linter.style.haveILetI false in
private theorem native_two_form_covariance_from_chart_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI := S.endGeometry.fiberBundle;
  letI := S.endGeometry.vectorBundle;
  letI := S.endGeometry.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (U : ASDWeightedGauge.ContinuousGauge E) (A B : ASDClosedGraph.TwoForm E),
    (∀ (c : P) (i j : Fin 4),
      let e := extChartAt (𝓡 4) c
      let O := e.target ∩ e.symm ⁻¹'
        ((Subtype.val ⁻¹' HermitianLocalUnitaryFrame.frameDomain E c.val) ∩
          (trivializationAt ad (ASDAdjoint.Fiber E) c).baseSet ∩
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).baseSet)
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
        let q := e.symm z
        let X := chartFrame c z i
        let Y := chartFrame c z j
        ASDAdjoint.AdjointFiber.toEnd _ (B q ![X,Y]) * (U.map q).toContinuousLinearMap =
          (U.map q).toContinuousLinearMap * ASDAdjoint.AdjointFiber.toEnd _ (A q ![X,Y])) →
    ∀ᵐ q ∂S.measure, ∀ (v w : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (B q ![v,w]) (U.map q s) =
        U.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q ![v,w]) s) := by
  classical
  intro K disk ν omega S G P E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI := G.ambientSecondCountable
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro ad hGeom U A B hLocal
  let window (c : P) : Set P :=
    (Subtype.val ⁻¹' HermitianLocalUnitaryFrame.frameDomain E c.val) ∩
      (trivializationAt ad (ASDAdjoint.Fiber E) c).baseSet ∩
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).baseSet
  let patch (c : P) : Set P := (extChartAt (𝓡 4) c).source ∩ window c
  have hOpen (c : P) : IsOpen (patch c) :=
    (isOpen_extChartAt_source c).inter
      (((frameSet_open E c).inter
        (trivializationAt ad (ASDAdjoint.Fiber E) c).open_baseSet).inter
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).open_baseSet)
  have hSelf (c : P) : c ∈ patch c :=
    ⟨mem_extChartAt_source c,
      ⟨frameSet_self E c, mem_baseSet_trivializationAt _ _ _⟩,
      mem_baseSet_trivializationAt _ _ _⟩
  obtain ⟨centers, hCount, hCover⟩ := TopologicalSpace.isOpen_iUnion_countable patch hOpen
  letI : Countable centers := hCount.to_subtype
  let RowEq (q : P) := ∀ (v w : TangentSpace (𝓡 4) q) (s : E.Fiber q),
    ASDAdjoint.AdjointFiber.toEnd _ (B q ![v,w]) (U.map q s) =
      U.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q ![v,w]) s)
  have hPatch (c : P) : ∀ᵐ q ∂S.measure, q ∈ patch c → RowEq q := by
    let e := extChartAt (𝓡 4) c
    let O := e.target ∩ e.symm ⁻¹' window c
    have hFamily : ∀ᵐ q ∂S.measure, ∀ i j : Fin 4, q ∈ e.source →
        e q ∈ O → let y := e.symm (e q)
          ASDAdjoint.AdjointFiber.toEnd _
            (B y ![chartFrame c (e q) i,chartFrame c (e q) j]) * (U.map y).toContinuousLinearMap =
          (U.map y).toContinuousLinearMap * ASDAdjoint.AdjointFiber.toEnd _
            (A y ![chartFrame c (e q) i,chartFrame c (e q) j]) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        originalChartLebesgueAE_returnsToMetricVolume S hGeom c _ (hLocal c i j)
    filter_upwards [hFamily] with q hq hN
    have hs : q ∈ e.source := hN.1
    let z := e q
    let y := e.symm z
    have hy : y = q := e.left_inv hs
    have hz : z ∈ e.target := e.map_source hs
    have hyIn : y ∈ window c := hy.symm ▸ hN.2
    have hO : z ∈ O := ⟨hz,hyIn⟩
    suffices hyRows : RowEq y by rwa [hy] at hyRows
    intro v w s
    let F := E.Fiber y
    let L : ASDAdjoint.Fiber E y →L[ℝ] F := adjointEvaluation (U.map y s)
    let M : ASDAdjoint.Fiber E y →L[ℝ] F :=
      ((U.map y).toContinuousLinearMap.restrictScalars ℝ) ∘L adjointEvaluation s
    let f := L.compContinuousMultilinearMap (B y).toContinuousMultilinearMap
    let g := M.compContinuousMultilinearMap (A y).toContinuousMultilinearMap
    have hf : f = g := by
      apply ContinuousMultilinearMap.toMultilinearMap_injective
      apply Module.Basis.ext_multilinear (fun _ : Fin 2 => originalActualTangentChartBasis c z hz)
      intro β
      simp only [originalActualTangentChartBasis_value]
      have hβ : (fun i => chartFrame c z (β i)) = ![chartFrame c z (β 0),chartFrame c z (β 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [hβ]
      exact congrArg (fun K : F →L[ℂ] F => K s) (hq (β 0) (β 1) hs hO)
    exact congrArg (fun T => T ![v,w]) hf
  have hChosen : ∀ᵐ q ∂S.measure, ∀ c : centers, q ∈ patch c.val → RowEq q :=
    ae_all_iff.mpr fun c => hPatch c.val
  filter_upwards [hChosen] with q hq
  have hm : q ∈ ⋃ c ∈ centers, patch c := by
    rw [hCover]
    exact mem_iUnion.mpr ⟨q,hSelf q⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp hm
  obtain ⟨hCenter, hqc⟩ := mem_iUnion.mp hc
  exact hq ⟨c,hCenter⟩ hqc

end NativeChartGluing

private def expectedNativeGlueType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let represents := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m;
  let weak := ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1);
  let conj := fun (u : S.Gauge) (Fa Fb : TForm) (q : P) =>
    ∀ (v w : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Fb q ![v,w]) ((gm u).map q s) =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s);
  (∀ (a b : S.Configuration) (u : S.Gauge), inter u a b →
    ∀ (A B : ASDAdjoint.CovariantTensor E 1) (dA dB : ASDAdjoint.CovariantTensor E 2)
        (R Fa Fb : TForm),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) a A →
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) b B →
      CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis A dA →
      CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis B dB →
      ASDClosedGraph.CurvatureRepresents E Aref R →
      ASDClosedGraph.WeakCurvatureIdentity E μ A dA R Fa →
      ASDClosedGraph.WeakCurvatureIdentity E μ B dB R Fb →
      ∀ (c : P) (i j : Fin 4),
        let e := extChartAt (𝓡 4) c;
        let q := e.symm;
        let O := e.target ∩ q ⁻¹' ((Subtype.val ⁻¹'
          KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.frameDomain E c.val) ∩
          (trivializationAt ad (ASDAdjoint.Fiber E) c).baseSet ∩
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).baseSet);
        ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
          let x := q z;
          let X := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame c z i;
          let Y := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame c z j;
          ASDAdjoint.AdjointFiber.toEnd _ (Fb x ![X,Y]) * ((gm u).map x).toContinuousLinearMap =
            ((gm u).map x).toContinuousLinearMap * ASDAdjoint.AdjointFiber.toEnd _ (Fa x ![X,Y])) →

  ∀ (a b : S.Configuration), S.Equivalent a b →
    ∃ u : S.Gauge,
      inter u a b ∧
      (∃ Fa Fb : TForm, represents a Fa ∧ represents b Fb) ∧
      (∀ Fa Fb : TForm, represents a Fa → represents b Fb →
        ∀ᵐ q ∂μ, conj u Fa Fb q ∧
          conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q) ∧
      (weak a ↔ weak b)

theorem the_same_original_chart_rows_give_actual_weak_curvature_and_asd_invariance : expectedNativeGlueType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro m TForm Tan inter gm represents weak conj hLocal a b hEq
  obtain ⟨u,hInter⟩ := hEq
  let k := m - 1
  have hk : 0 < k := by
    have hm : 4 ≤ m := hGeom.order_admissible
    omega
  let j₀ : Fin k := ⟨0,hk⟩
  obtain ⟨R, hR, _, _⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  let Phys (x : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k (fun _ => 1) x A
  let First (A : ASDAdjoint.CovariantTensor E 1) (dA : ASDAdjoint.CovariantTensor E 2) :=
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis A dA
  have hWitness (x : S.Configuration) :
      ∃ (A : ASDAdjoint.CovariantTensor E 1) (dA : ASDAdjoint.CovariantTensor E 2), Phys x A ∧ First A dA := by
    obtain ⟨T, _, _, hPhys⟩ :=
      OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
        S hGeom 1 k x
    refine ⟨T.val (0 : Fin (k+1)), T.val j₀.succ, ?_, ?_⟩
    · simpa only [one_smul] using hPhys (fun _ => 1)
    · exact T.property.2.1 j₀
  obtain ⟨A, dA, hA, hdA⟩ := hWitness a
  obtain ⟨B, dB, hB, hdB⟩ := hWitness b
  let C (T : ASDAdjoint.CovariantTensor E 1) (dT : ASDAdjoint.CovariantTensor E 2) : TForm := fun q => by
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) := inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) := inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt (T q) (dT q) (R q)
  let FA := C A dA
  let FB := C B dB
  have hCurv (T : ASDAdjoint.CovariantTensor E 1) (dT : ASDAdjoint.CovariantTensor E 2) :
      ASDClosedGraph.WeakCurvatureIdentity E μ T dT R (C T dT) := by
    refine Eventually.of_forall (fun q v w s => ?_)
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) := inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) := inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt_action (T q) (dT q) (R q) v w s
  have hFA : represents a FA := ⟨A,dA,R,hA,hdA,hR,hCurv A dA⟩
  have hFB : represents b FB := ⟨B,dB,R,hB,hdB,hR,hCurv B dB⟩
  have hConj : ∀ᵐ q ∂μ, conj u FA FB q :=
    native_two_form_covariance_from_chart_rows S hGeom (gm u) FA FB
      (hLocal a b u hInter A B dA dB R FA FB hA hB hdA hdB hR (hCurv A dA) (hCurv B dB))
  have hSame (x : S.Configuration) (F F' : TForm) (hF : represents x F) (hF' : represents x F') :
      ∀ᵐ q ∂μ, F q = F' q := by
    obtain ⟨T,dT,R₁,hT,hdT,hR₁,hC⟩ := hF
    obtain ⟨T',dT',R₂,hT',hdT',hR₂,hC'⟩ := hF'
    have h := OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom x T T' dT dT' F F' R₁ R₂ hT hT' hdT hdT' hR₁ hR₂ hC hC'
    exact h.mono fun _ hz => hz.2.2
  have hHodge (Fa Fb : TForm) (q : P) (h : conj u Fa Fb q) :
      conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q := by
    intro v w s
    let U := (gm u).map q
    let L : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q := adjointEvaluation (U s)
    let M : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
      (U.toContinuousLinearMap.restrictScalars ℝ) ∘L adjointEvaluation s
    exact same_hodge_evaluation g q (Fa q) (Fb q) L M (fun v w => h v w s) v w
  have hAll (Fa Fb : TForm) (ha : represents a Fa) (hb : represents b Fb) :
      ∀ᵐ q ∂μ, conj u Fa Fb q ∧
        conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q := by
    filter_upwards [hConj, hSame a Fa FA ha hFA, hSame b Fb FB hb hFB] with q hq haQ hbQ
    have h' : conj u Fa Fb q := by
      intro v w s
      change ASDAdjoint.AdjointFiber.toEnd _ (Fb q ![v,w]) ((gm u).map q s) =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s)
      rw [haQ, hbQ]
      exact hq v w s
    exact ⟨h',hHodge Fa Fb q h'⟩
  let SD (F : TForm) := ASDClosedGraph.selfDualPart E g F
  have hZero (x : S.Configuration) (F : TForm) (hF : represents x F) :
      weak x ↔ ∀ᵐ q ∂μ, SD F q = 0 := by
    constructor
    · intro hx
      obtain ⟨A,dA,R',F',ha,hda,hr,hc,hz⟩ := hx
      have hF' : represents x F' := ⟨A,dA,R',ha,hda,hr,hc⟩
      filter_upwards [hz, hSame x F F' hF hF'] with q hZ hQ
      change (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = 0
      rw [hQ]
      exact hZ
    · intro h
      obtain ⟨A,dA,R',ha,hda,hr,hc⟩ := hF
      exact ⟨A,dA,R',F,ha,hda,hr,hc,h⟩
  have hZeroEquiv : (∀ᵐ q ∂μ, SD FA q = 0) ↔ (∀ᵐ q ∂μ, SD FB q = 0) := by
    constructor
    · intro hZ
      filter_upwards [hZ,hAll FA FB hFA hFB] with q hZq hq
      apply (end_evaluation_vanish_iff (SD FB q)).mpr
      intro v w s
      let U := (gm u).map q
      have h := hq.2 v w (U.symm s)
      have ha0 := (end_evaluation_vanish_iff (SD FA q)).mp hZq v w (U.symm s)
      change ASDAdjoint.AdjointFiber.toEnd _ (SD FB q ![v,w]) (U (U.symm s)) =
        U (ASDAdjoint.AdjointFiber.toEnd _ (SD FA q ![v,w]) (U.symm s)) at h
      rw [U.apply_symm_apply, ha0, map_zero] at h
      exact h
    · intro hZ
      filter_upwards [hZ,hAll FA FB hFA hFB] with q hZq hq
      apply (end_evaluation_vanish_iff (SD FA q)).mpr
      intro v w s
      let U := (gm u).map q
      have h := hq.2 v w s
      have hb0 := (end_evaluation_vanish_iff (SD FB q)).mp hZq v w (U s)
      change ASDAdjoint.AdjointFiber.toEnd _ (SD FB q ![v,w]) (U s) =
        U (ASDAdjoint.AdjointFiber.toEnd _ (SD FA q ![v,w]) s) at h
      rw [hb0, ← U.map_zero] at h
      exact U.injective h.symm
  exact ⟨u,hInter,⟨FA,FB,hFA,hFB⟩,hAll,
    (hZero a FA hFA).trans (hZeroEquiv.trans (hZero b FB hFB).symm)⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
