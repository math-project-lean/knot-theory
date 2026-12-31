import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalSphereNormalCollarHasItsActualStrongFrozenEstimate
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroClosedHalfHasItsActualC2EvenExtension

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannPhysicalCollarHasItsActualLocalHessianLpEstimate

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1034:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B954_B1031_B1032"

private abbrev X := S4StereographicMetric.E4
private abbrev Iso := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev V (O : Iso) : Set X := {x | 0 < inner ℝ x (O (b n))}
private abbrev B : Set X := Metric.ball (0 : X) 1
private abbrev θ (O : Iso) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)
private abbrev F (O : Iso) (z : X) := (1 - t z) • θ O z
private abbrev J (O : Iso) (x : X) :=
  tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n
private abbrev G (O : Iso) (z : X) : Mat :=
  fun i j => inner ℝ (fderiv ℝ (F O) z (b i)) (fderiv ℝ (F O) z (b j))
private abbrev alpha (O : Iso) (z : X) := @Inv.inv Mat Matrix.inv (G O z)
private abbrev d (v : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ v x (b i)
private abbrev dd (v : X → ℝ) (i j : Fin 4) := d (d v i) j
private def lap (v : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, dd v i i x
private abbrev beta (O : Iso) (i : Fin 4) (z : X) :=
  lap (fun x => inner ℝ (J O x) (b i)) (F O z)
private def LB (O : Iso) (v : X → ℝ) (z : X) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * dd v i j z) +
    ∑ i : Fin 4, beta O i z * d v i z

private def coord (i : Fin 4) : X →L[ℝ] ℝ := innerSL ℝ (b i)
private abbrev key (g : X → X) (i : Fin 4) := fun x => inner ℝ (g x) (b i)
private theorem key_eq (g : X → X) (i : Fin 4) : key g i = coord i ∘ g := by
  funext x
  exact real_inner_comm _ _

private theorem basis_repr (z : X) : ∑ i : Fin 4, coord i z • b i = z := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  simpa only [coord, innerSL_apply_apply, e, EuclideanSpace.basisFun_apply, b,
    S4StereographicMetric.basis] using e.sum_repr' z

private theorem eval_repr (L : X →L[ℝ] ℝ) (z : X) :
    (∑ i : Fin 4, coord i z * L (b i)) = L z := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fun v : X => L v) (basis_repr z)

private theorem dkey {g : X → X} {x : X} (hg : DifferentiableAt ℝ g x) (i k : Fin 4) :
    d (key g i) k x = coord i (fderiv ℝ g x (b k)) := by
  rw [key_eq]
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b k))
    (((coord i).hasFDerivAt.comp x hg.hasFDerivAt).fderiv)

private theorem d_comp {f : X → ℝ} {g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    d (f ∘ g) k x = ∑ i : Fin 4, d f i (g x) * d (key g i) k x := by
  change fderiv ℝ (f ∘ g) x (b k) = _
  rw [fderiv_comp x hf hg, ContinuousLinearMap.comp_apply,
    ← eval_repr (fderiv ℝ f (g x)) (fderiv ℝ g x (b k))]
  exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans
    (congrArg (d f i (g x) * ·) (dkey hg i k).symm)

private abbrev P : Set X := {z | 0 ≤ t z}
private abbrev Ppos : Set X := {z | 0 < t z}
private abbrev C : Set X := Metric.closedBall (0 : X) 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev dP (v : X → ℝ) (i : Fin 4) (z : X) := fderivWithin ℝ v P z (b i)
private abbrev dc (v : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ v C x (b i)
private abbrev ddc (v : X → ℝ) (i j : Fin 4) := dc (dc v i) j
private def lapC (v : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, ddc v i i x
private abbrev R (z : X) := z - (2 * t z) • b n
private abbrev extendEven (v : X → ℝ) (z : X) :=
  if z ∈ P then v z else (1 : ℝ) * v (R z)
private abbrev jac (O : Iso) (z : X) := Real.sqrt (Matrix.det (G O z))

private structure Chart (O : Iso) : Prop where
  openU : IsOpen U
  openV : IsOpen (V O)
  smoothF : ContDiffOn ℝ ∞ (F O) U
  smoothJ : ContDiffOn ℝ ∞ (J O) (V O)
  mapF : MapsTo (F O) U (V O)
  invF : ∀ z ∈ U, J O (F O z) = z
  invJ : ∀ x ∈ V O, F O (J O x) = x
  ballF : ∀ z ∈ U, (F O z ∈ B ↔ 0 < t z)
  sphereF : ∀ z ∈ U, (F O z ∈ Metric.sphere (0 : X) 1 ↔ t z = 0)
  normalF : ∀ z ∈ U, fderiv ℝ (F O) z (b n) = -θ O z
  jacPos : ∀ z ∈ U, 0 < jac O z
  jacCont : ContinuousOn (jac O) U
  alphaCont : ContinuousOn (alpha O) U
  changeVolume : ∀ (Q : Set X), MeasurableSet Q → Q ⊆ U → ∀ h : X → ℝ,
    (∫ x in F O '' Q, h x ∂(volume : Measure X)) =
      ∫ z in Q, jac O z * h (F O z) ∂(volume : Measure X)

private theorem t_eq_coord (z : X) : t z = coord n z := real_inner_comm _ _

private theorem t_cont : Continuous t := by
  have h : t = coord n := funext t_eq_coord
  rw [h]
  exact (coord n).continuous

private theorem open_positive : IsOpen Ppos := isOpen_lt continuous_const t_cont

private theorem n_self : t (b n) = 1 := by
  have hb : ‖b n‖ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one n
  change inner ℝ (b n) (b n) = 1
  rw [real_inner_self_eq_norm_sq, hb, one_pow]

private theorem unique_half : UniqueDiffOn ℝ P := by
  have hEq : P = (coord n) ⁻¹' Ici (0 : ℝ) := by ext z; simp [P, t_eq_coord]
  have hc : Convex ℝ P := by
    rw [hEq]
    exact (convex_Ici (0 : ℝ)).linear_preimage (coord n).toLinearMap
  refine uniqueDiffOn_convex hc ⟨b n, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hm : b n ∈ Ppos := by change 0 < t (b n); rw [n_self]; norm_num
  exact mem_of_superset (open_positive.mem_nhds hm) (fun _ hz => show 0 ≤ t _ from le_of_lt (show 0 < t _ from hz))

private theorem unique_ball : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    Metric.ball_subset_closedBall

private theorem q_image {O : Iso} (h : Chart O) {Q : Set X} (hQ : IsOpen Q) (hQU : Q ⊆ U) :
    IsOpen (F O '' Q) := by
  have he : F O '' Q = V O ∩ (J O) ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h.mapF (hQU hz), by change J O (F O z) ∈ Q; rw [h.invF z (hQU hz)]; exact hz⟩
    · rintro ⟨hx, hJx⟩
      exact ⟨J O x, hJx, h.invJ x hx⟩
  rw [he]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hJx : ContinuousAt (J O) x :=
    (h.smoothJ.continuousOn x hx.1).continuousAt (h.openV.mem_nhds hx.1)
  exact inter_mem (h.openV.mem_nhds hx.1) (hJx (hQ.mem_nhds hx.2))

private theorem cutoff_family {r : ℝ} (hr : 0 < r) :
    ∃ a : X → ℝ, ContDiff ℝ ∞ a ∧ tsupport a ⊆ Metric.ball (0 : X) r ∧
      EqOn a (fun _ => 1) (Metric.ball (0 : X) (r / 2)) ∧
      ∀ z, t z = 0 → d a n z = 0 := by
  have hR : 0 < r / 2 := by linarith
  have hR' : r / 2 < 3 * r / 4 := by linarith
  have hR'' : 3 * r / 4 < r := by linarith
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨(r / 2) ^ 2, (3 * r / 4) ^ 2, by positivity, sq_lt_sq' (by linarith) hR'⟩
  let q : X → ℝ := fun z => ‖z‖ ^ 2
  let a : X → ℝ := χ ∘ q
  have hq : ContDiff ℝ ∞ q := contDiff_norm_sq ℝ
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have ha : ContDiff ℝ ∞ a := hχ.comp hq
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · have hsubset : tsupport a ⊆ Metric.closedBall (0 : X) (3 * r / 4) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro z hz
      by_contra hn
      have hlt : 3 * r / 4 < ‖z‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
      have hout : q z ∉ Metric.ball (0 : ℝ) χ.rOut := by
        change ¬ dist (‖z‖ ^ 2) 0 < (3 * r / 4) ^ 2
        rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
        exact not_lt.mpr (sq_le_sq' (by linarith [norm_nonneg z]) hlt.le)
      change a z ≠ 0 at hz
      have hz0 : χ (q z) = 0 := by
        apply Function.notMem_support.mp
        rwa [χ.support_eq]
      exact hz hz0
    exact hsubset.trans (Metric.closedBall_subset_ball hR'')
  · intro z hz
    apply χ.one_of_mem_closedBall
    have hlt : ‖z‖ < r / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    change dist (‖z‖ ^ 2) 0 ≤ (r / 2) ^ 2
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
    exact sq_le_sq' (by linarith [norm_nonneg z]) hlt.le
  · intro z hz
    change fderiv ℝ ((χ : ℝ → ℝ) ∘ q) z (b n) = 0
    have hdz : fderiv ℝ q z (b n) = 0 := by
      change fderiv ℝ (fun z : X => ‖z‖ ^ 2) z (b n) = 0
      rw [fderiv_norm_sq_apply]
      have hInner : inner ℝ z (b n) = 0 := hz
      rw [smul_apply, innerSL_apply_apply, hInner, smul_zero]
    rw [fderiv_comp z (hχ.differentiable (by simp) _) (hq.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, hdz, map_zero]

private theorem half_smooth {O : Iso} (h : Chart O) {a u : X → ℝ}
    (ha : ContDiff ℝ ∞ a) (hSa : tsupport a ⊆ U) (haN : ∀ z, t z = 0 → d a n z = 0)
    (hu : ContDiffOn ℝ 2 u C) (huN : ∀ θ : S, fderivWithin ℝ u C (θ : X) (θ : X) = 0) :
    let w : X → ℝ := fun z => a z * u (F O z);
    ContDiffOn ℝ 2 w P ∧ (∀ z, t z = 0 → dP w n z = 0) := by
  intro w
  have hmap : MapsTo (F O) (U ∩ P) C := by
    intro z hz
    rcases eq_or_lt_of_le (show 0 ≤ t z from hz.2) with he | hlt
    · exact Metric.sphere_subset_closedBall ((h.sphereF z hz.1).mpr he.symm)
    · exact Metric.ball_subset_closedBall ((h.ballF z hz.1).mpr hlt)
  have hW : ContDiffOn ℝ 2 w (U ∩ P) :=
    ((ha.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn).mul
      (hu.comp ((h.smoothF.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono inter_subset_left) hmap)
  have hSupp : tsupport w ⊆ tsupport a := by
    apply closure_minimal _ (isClosed_tsupport a)
    intro z hz
    by_contra hn
    change a z * u (F O z) ≠ 0 at hz
    exact hz (by rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])
  constructor
  · intro z hzP
    by_cases hz : z ∈ U
    · have hm : U ∩ P ∈ 𝓝[P] z := by
        rw [inter_comm]
        exact inter_mem_nhdsWithin P (h.openU.mem_nhds hz)
      exact (hW z ⟨hz, hzP⟩).mono_of_mem_nhdsWithin hm
    · have hs : z ∉ tsupport w := fun hw => hz (hSa (hSupp hw))
      have he : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
      have hz0 : ContDiffAt ℝ 2 (fun _ : X => (0 : ℝ)) z := contDiffAt_const
      exact (hz0.congr_of_eventuallyEq he).contDiffWithinAt
  · intro z hzN
    have hzP : z ∈ P := by change 0 ≤ t z; rw [hzN]
    by_cases hz : z ∈ U
    · have hFo : DifferentiableAt ℝ (F O) z :=
        (h.smoothF.contDiffAt (h.openU.mem_nhds hz)).differentiableAt (by simp)
      have hAO : DifferentiableAt ℝ a z := ha.differentiable (by simp) z
      let Du := fderivWithin ℝ u C (F O z)
      let Df := fderiv ℝ (F O) z
      have hUF : HasFDerivWithinAt (u ∘ F O) (Du.comp Df) (U ∩ P) z :=
        ((hu.differentiableOn (by norm_num)) _ (hmap ⟨hz, hzP⟩)).hasFDerivWithinAt.comp
          z hFo.hasFDerivAt.hasFDerivWithinAt hmap
      have hwd := hAO.hasFDerivAt.hasFDerivWithinAt.mul hUF
      have hm : U ∩ P ∈ 𝓝[P] z := by
        rw [inter_comm]
        exact inter_mem_nhdsWithin P (h.openU.mem_nhds hz)
      have hd := (hwd.mono_of_mem_nhdsWithin hm).fderivWithin (unique_half z hzP)
      have hFz : F O z = θ O z := by change (1 - t z) • θ O z = _; rw [hzN, sub_zero, one_smul]
      have hN : Du (F O z) = 0 :=
        huN ⟨F O z, (h.sphereF z hz).mpr hzN⟩
      change fderivWithin ℝ (a * (u ∘ F O)) P z (b n) = 0
      rw [hd]
      change a z * Du (Df (b n)) + u (F O z) * d a n z = 0
      change a z * Du (fderiv ℝ (F O) z (b n)) + u (F O z) * d a n z = 0
      rw [h.normalF z hz, ← hFz, map_neg, hN, haN z hzN]
      ring
    · have hs : z ∉ tsupport w := fun hw => hz (hSa (hSupp hw))
      exact congrArg (fun L : X →L[ℝ] ℝ => L (b n))
        ((HasFDerivWithinAt.of_notMem_tsupport (𝕜 := ℝ) (s := P) hs).fderivWithin (unique_half z hzP))

private theorem indicator_support {a u : X → ℝ} :
    tsupport (P.indicator (fun z => a z * u z)) ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport a)
  intro z hz
  by_contra hn
  change P.indicator (fun z => a z * u z) z ≠ 0 at hz
  apply hz
  by_cases h : z ∈ P
  · rw [indicator_of_mem h, image_eq_zero_of_notMem_tsupport hn, zero_mul]
  · exact indicator_of_notMem h _

private theorem extend_cutoff {O : Iso} (h : Chart O) {a u : X → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : ContDiff ℝ ∞ a) (hSa : tsupport a ⊆ Metric.ball (0 : X) r)
    (hKU : Metric.closedBall (0 : X) r ⊆ U)
    (haN : ∀ z, t z = 0 → d a n z = 0)
    (hu : ContDiffOn ℝ 2 u C) (huN : ∀ θ : S, fderivWithin ℝ u C (θ : X) (θ : X) = 0) :
    let w : X → ℝ := fun z => a z * u (F O z);
    let v : X → ℝ := extendEven w;
    ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ tsupport v ⊆ Metric.ball (0 : X) r ∧
      EqOn v w P ∧ (∀ z, t z = 0 → d v n z = 0) := by
  intro w v
  obtain ⟨hw, hwN⟩ := half_smooth h ha (hSa.trans (Metric.ball_subset_closedBall.trans hKU)) haN hu huN
  have hR :=
    OriginalNormalZeroClosedHalfHasItsActualC2EvenExtension.original_homogeneous_normal_closed_half_extends_with_its_literal_two_jets
      w hw hwN
  obtain ⟨hC, hS⟩ := hR.2.2.2.2.2 r hr (indicator_support.trans hSa)
  exact ⟨hR.1, hC, hS, hR.2.1, hR.2.2.2.2.1⟩

private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev normP (p : ℝ) (ν : Measure X) (f : X → ℝ) := (eLpNorm f (ep p) ν).toReal

private theorem norm_add {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p) {f g : X → ℝ}
    (hf : MemLp f (ep p) ν) (hg : MemLp g (ep p) ν) :
    normP p ν (f + g) ≤ normP p ν f + normP p ν g := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (μ := ν) (f := f) (g := g) hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

private theorem norm_sum {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p) {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) (ep p) ν) :
    normP p ν (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, normP p ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : eLpNorm (0 : X → ℝ) (ep p) ν = 0 := eLpNorm_zero
    change (eLpNorm (0 : X → ℝ) (ep p) ν).toReal ≤ 0
    rw [hzero, ENNReal.toReal_zero]
  | @insert i s hi ih =>
    have hmem : ∀ j ∈ s, MemLp (f j) (ep p) ν :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (norm_add hp (hf i (Finset.mem_insert_self _ _)) (memLp_finsetSum _ hmem)).trans
      (add_le_add le_rfl (ih hmem))

private theorem norm_root {p : ℝ} {ν : Measure X} (hp : 0 < p) {f : X → ℝ}
    (hf : MemLp f (ep p) ν) :
    eLpNorm f (ep p) ν = (∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private abbrev vol : Measure X := volume
private abbrev μ : Measure X := vol.restrict B
private abbrev μP : Measure X := vol.restrict P

private theorem norm_mono_measure {p : ℝ} {ν₀ ν₁ : Measure X} (h : ν₀ ≤ ν₁)
    {f : X → ℝ} (hf : MemLp f (ep p) ν₁) :
    normP p ν₀ f ≤ normP p ν₁ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ h)

private theorem norm_majorant {p K : ℝ} {ν : Measure X} {f g : X → ℝ} (hK : 0 ≤ K)
    (hf : MemLp f (ep p) ν) (hg : MemLp g (ep p) ν)
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ K * ‖g x‖) :
    normP p ν f ≤ K * normP p ν g := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable h (ep p)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using hr

private theorem moment_integrable {p : ℝ} {ν : Measure X} {f : X → ℝ} (hp : 0 < p)
    (hf : MemLp f (ep p) ν) : Integrable (fun x => |f x| ^ p) ν := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

private theorem norm_moment {p : ℝ} {ν : Measure X} {f : X → ℝ} (hp : 0 < p)
    (hf : MemLp f (ep p) ν) :
    normP p ν f = (∫ x : X, |f x| ^ p ∂ν) ^ (1 / p) := by
  have hh := congrArg ENNReal.toReal (norm_root hp hf)
  rw [← ENNReal.toReal_rpow] at hh
  have hein := (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x : X => Real.rpow_nonneg (abs_nonneg (f x)) p))
    (moment_integrable hp hf).aestronglyMeasurable)
  rw [← hein] at hh
  exact hh

private theorem compact_lp {p : ℝ} {K Q : Set X} (hK : IsCompact K)
    (hQ : MeasurableSet Q) (hQK : Q ⊆ K) {f : X → ℝ} (hf : ContinuousOn f K) :
    MemLp f (ep p) (vol.restrict Q) := by
  let _ : IsFiniteMeasure (vol.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hQK).trans_lt hK.measure_lt_top⟩
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hf
  apply (memLp_const L).mono' ((hf.mono hQK).aestronglyMeasurable hQ)
  filter_upwards [ae_restrict_mem hQ] with x hx
  exact hL x (hQK hx)

private theorem physical_lp {p : ℝ} {f : X → ℝ} (hf : ContinuousOn f C) :
    MemLp f (ep p) μ :=
  compact_lp (isCompact_closedBall (0 : X) 1) Metric.isOpen_ball.measurableSet
    Metric.ball_subset_closedBall hf

private theorem jac_bounds {O : Iso} (h : Chart O) {r : ℝ} (hr : 0 < r)
    (hQ : Metric.closedBall (0 : X) r ⊆ U) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
      ∀ z ∈ Metric.closedBall (0 : X) r, l ≤ jac O z ∧ jac O z ≤ L := by
  have hK := isCompact_closedBall (0 : X) r
  have hne : (Metric.closedBall (0 : X) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have hj := h.jacCont.mono hQ
  obtain ⟨z, hz, hlo⟩ := hK.exists_isMinOn hne hj
  obtain ⟨w, hw, hhi⟩ := hK.exists_isMaxOn hne hj
  exact ⟨jac O z, jac O w, h.jacPos z (hQ hz), h.jacPos w (hQ hw),
    fun _ hx => ⟨hlo hx, hhi hx⟩⟩

private theorem chart_norms {p r l L : ℝ} (hp : 0 < p) {O : Iso} (h : Chart O)
    (hKU : Metric.closedBall (0 : X) r ⊆ U)
    (hl : 0 < l) (hL : 0 < L)
    (hJac : ∀ z ∈ Metric.closedBall (0 : X) r, l ≤ jac O z ∧ jac O z ≤ L)
    {Q : Set X} (hQ : IsOpen Q) (hQK : Q ⊆ Metric.closedBall (0 : X) r) (hQP : Q ⊆ Ppos)
    {g : X → ℝ} (hg : ContinuousOn g C) :
    let ν := vol.restrict Q;
    let ν' := vol.restrict (F O '' Q);
    MemLp g (ep p) ν' ∧ MemLp (g ∘ F O) (ep p) ν ∧
    normP p ν (g ∘ F O) ≤ (1 / l) ^ (1 / p) * normP p ν' g ∧
    normP p ν' g ≤ L ^ (1 / p) * normP p ν (g ∘ F O) := by
  intro ν ν'
  have hQU := hQK.trans hKU
  have hΩC : F O '' Q ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact Metric.ball_subset_closedBall ((h.ballF z (hQU hz)).2 (hQP hz))
  have hGO : MemLp g (ep p) ν' :=
    compact_lp (isCompact_closedBall (0 : X) 1) (q_image h hQ hQU).measurableSet hΩC hg
  let K := Metric.closedBall (0 : X) r ∩ P
  have hP : IsClosed P := isClosed_le continuous_const t_cont
  have hK : IsCompact K := (isCompact_closedBall (0 : X) r).inter_right hP
  have hFK : MapsTo (F O) K C := by
    intro z hz
    rcases eq_or_lt_of_le (show 0 ≤ t z from hz.2) with he | hlt
    · exact Metric.sphere_subset_closedBall ((h.sphereF z (hKU hz.1)).2 he.symm)
    · exact Metric.ball_subset_closedBall ((h.ballF z (hKU hz.1)).2 hlt)
  have hPK : Q ⊆ K := fun z hz => ⟨hQK hz, show 0 ≤ t z from le_of_lt (show 0 < t z from hQP hz)⟩
  have hGP : MemLp (g ∘ F O) (ep p) ν :=
    compact_lp hK hQ.measurableSet hPK (hg.comp (h.smoothF.continuousOn.mono
      (inter_subset_left.trans hKU)) hFK)
  let f : X → ℝ := fun x => |g x| ^ p
  let fg : X → ℝ := f ∘ F O
  let Jf : X → ℝ := fun z => jac O z * fg z
  have hi : Integrable fg ν := moment_integrable hp hGP
  have hz : ∀ᵐ z ∂ν, z ∈ Q := ae_restrict_mem hQ.measurableSet
  have hnon (z : X) : 0 ≤ fg z := Real.rpow_nonneg (abs_nonneg _) _
  have hJmeas : AEStronglyMeasurable (jac O) ν :=
    (h.jacCont.mono hQU).aestronglyMeasurable hQ.measurableSet
  have hJint : Integrable Jf ν := by
    apply (hi.const_mul L).mono' (hJmeas.mul hi.aestronglyMeasurable)
    filter_upwards [hz] with z hzQ
    have hh := hJac z (hQK hzQ)
    change ‖jac O z * fg z‖ ≤ L * fg z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hl.le.trans hh.1) (hnon z))]
    exact mul_le_mul_of_nonneg_right hh.2 (hnon z)
  have hChange : (∫ x : X, f x ∂ν') = ∫ z : X, Jf z ∂ν :=
    h.changeVolume Q hQ.measurableSet hQU f
  have hUpper : (∫ x : X, f x ∂ν') ≤ L * ∫ z : X, fg z ∂ν := by
    rw [hChange, ← integral_const_mul]
    apply integral_mono_ae hJint (hi.const_mul L)
    filter_upwards [hz] with z hzQ
    exact mul_le_mul_of_nonneg_right (hJac z (hQK hzQ)).2 (hnon z)
  have hLower : l * (∫ z : X, fg z ∂ν) ≤ ∫ x : X, f x ∂ν' := by
    rw [hChange, ← integral_const_mul]
    apply integral_mono_ae (hi.const_mul l) hJint
    filter_upwards [hz] with z hzQ
    exact mul_le_mul_of_nonneg_right (hJac z (hQK hzQ)).1 (hnon z)
  have hiNon : 0 ≤ ∫ z : X, fg z ∂ν := integral_nonneg hnon
  have hoNon : 0 ≤ ∫ x : X, f x ∂ν' := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hp' : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  refine ⟨hGO, hGP, ?_, ?_⟩
  · rw [norm_moment hp hGP, norm_moment hp hGO]
    change (∫ z : X, fg z ∂ν) ^ (1 / p) ≤ (1 / l) ^ (1 / p) * (∫ x : X, f x ∂ν') ^ (1 / p)
    rw [← Real.mul_rpow (one_div_nonneg.mpr hl.le) hoNon]
    apply Real.rpow_le_rpow hiNon ?_ hp'
    rw [one_div_mul_eq_div, le_div_iff₀ hl, mul_comm _ l]
    exact hLower
  · rw [norm_moment hp hGO, norm_moment hp hGP]
    change (∫ x : X, f x ∂ν') ^ (1 / p) ≤ L ^ (1 / p) * (∫ z : X, fg z ∂ν) ^ (1 / p)
    rw [← Real.mul_rpow hL.le hiNon]
    exact Real.rpow_le_rpow hoNon hUpper hp'

private theorem plane_ae : ∀ᵐ z ∂vol, t z ≠ 0 := by
  have h :=
    OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets
  exact ae_iff.mpr (by simpa only [not_ne_iff] using h.2.2.1)

private theorem norm_half_support {p r : ℝ} {v : X → ℝ} (hv : MemLp v (ep p) μP)
    (hs : Function.support v ⊆ Metric.ball (0 : X) r) :
    normP p μP v = normP p (vol.restrict (Metric.ball (0 : X) r ∩ Ppos)) v := by
  have hEq : μP.restrict (Metric.ball (0 : X) r) =
      vol.restrict (Metric.ball (0 : X) r ∩ Ppos) := by
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
    apply Measure.restrict_congr_set
    filter_upwards [plane_ae] with z hz
    change (z ∈ Metric.ball (0 : X) r ∧ 0 ≤ t z) = (z ∈ Metric.ball (0 : X) r ∧ 0 < t z)
    exact propext (and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h (Ne.symm hz), le_of_lt⟩)
  have hN := eLpNorm_restrict_eq_of_support_subset hv.aestronglyMeasurable hs (p := ep p)
  rw [hEq] at hN
  exact congrArg ENNReal.toReal hN.symm

run_cmd recordBoundary "SAME_CLOSED_HALF_CUTOFF_AND_JACOBIAN"

private theorem dc_smooth {f : X → ℝ} (hf : ContDiffOn ℝ 2 f C)
    (i : Fin 4) : ContDiffOn ℝ 1 (dc f i) C :=
  (hf.fderivWithin unique_ball (by norm_num)).clm_apply contDiffOn_const

private theorem ddc_cont {f : X → ℝ} (hf : ContDiffOn ℝ 2 f C) (i j : Fin 4) :
    ContinuousOn (ddc f i j) C :=
  ((dc_smooth hf i).continuousOn_fderivWithin unique_ball (by norm_num)).clm_apply continuousOn_const

private theorem lapC_cont {f : X → ℝ} (hf : ContDiffOn ℝ 2 f C) : ContinuousOn (lapC f) C := by
  unfold lapC
  exact continuousOn_finsetSum _ fun i _ => ddc_cont hf i i

private theorem dc_interior (f : X → ℝ) (i : Fin 4) : EqOn (dc f i) (d f i) B := by
  intro x hx
  have hC : C ∈ 𝓝 x :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) (fderivWithin_of_mem_nhds hC)

private theorem open_d_eq {f g : X → ℝ} {Q : Set X} (hQ : IsOpen Q) (he : EqOn f g Q)
    (i : Fin 4) : EqOn (d f i) (d g i) Q := by
  intro x hx
  have hEq : f =ᶠ[𝓝 x] g :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Q from hQ.mem_nhds hx).mono fun _ hy => he hy
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) hEq.fderiv_eq

private theorem ddc_interior (f : X → ℝ) (i j : Fin 4) : EqOn (ddc f i j) (dd f i j) B := by
  intro x hx
  exact (dc_interior (dc f i) j hx).trans (open_d_eq Metric.isOpen_ball (dc_interior f i) j hx)

private theorem lap_interior (f : X → ℝ) : EqOn (lapC f) (lap f) B := by
  intro x hx
  unfold lapC lap
  exact Finset.sum_congr rfl fun i _ => ddc_interior f i i hx

private theorem d_sum {f : Fin 4 → X → ℝ} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (k : Fin 4) :
    d (fun y => ∑ i : Fin 4, f i y) k x = ∑ i : Fin 4, d (f i) k x := by
  change fderiv ℝ (fun y => ∑ i : Fin 4, f i y) x (b k) = _
  rw [fderiv_fun_sum (fun i _ => hf i), sum_apply]

private theorem d_mul {f g : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    d (fun y => f y * g y) i x = f x * d g i x + g x * d f i x := by
  change fderiv ℝ (fun y => f y * g y) x (b i) = _
  rw [fderiv_fun_mul hf hg]
  rfl

private theorem dd_mul {f g : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (i j : Fin 4) :
    dd (fun y => f y * g y) i j x = f x * dd g i j x + dd f i j x * g x +
      (d f j x * d g i x + d f i x * d g j x) := by
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  have hDf : DifferentiableAt ℝ (d f i) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (d g i) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have he : d (fun y => f y * g y) i =ᶠ[𝓝 x] (fun y => f y * d g i y + g y * d f i y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y yf yg
    exact d_mul (yf.differentiableAt (by norm_num)) (yg.differentiableAt (by norm_num)) i
  change fderiv ℝ (d (fun y => f y * g y) i) x (b j) = _
  rw [he.fderiv_eq]
  change d (fun y => f y * d g i y + g y * d f i y) j x = _
  have hAdd : d (fun y => f y * d g i y + g y * d f i y) j x =
      d (fun y => f y * d g i y) j x + d (fun y => g y * d f i y) j x :=
    congrArg (fun L : X →L[ℝ] ℝ => L (b j))
      (fderiv_fun_add (hf'.mul hDg) (hg'.mul hDf))
  rw [hAdd, d_mul hf' hDg, d_mul hg' hDf]
  ring

private theorem dd_comp {f : X → ℝ} {g : X → X} {x : X}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (k l : Fin 4) :
    dd (f ∘ g) k l x =
      (∑ i : Fin 4, ∑ j : Fin 4, (d (key g i) k x * d (key g j) l x) * dd f i j (g x)) +
        ∑ i : Fin 4, dd (key g i) k l x * d f i (g x) := by
  have hgDiff := hg.differentiableAt (by norm_num)
  have hfd (i : Fin 4) : DifferentiableAt ℝ (d f i) (g x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hkd (i : Fin 4) : DifferentiableAt ℝ (d (key g i) k) x := by
    have hki : ContDiffAt ℝ 2 (key g i) x := by
      rw [key_eq]
      exact (coord i).contDiff.contDiffAt.comp x hg
    exact ((hki.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (g y) :=
    hg.continuousAt.eventually (hf.eventually (by norm_num))
  have hGerm : d (f ∘ g) k =ᶠ[𝓝 x] (fun y => ∑ i : Fin 4, d f i (g y) * d (key g i) k y) := by
    filter_upwards [hNear, hg.eventually (by norm_num)] with y hyf hyg
    exact d_comp (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num)) k
  change fderiv ℝ (d (f ∘ g) k) x (b l) = _
  rw [hGerm.fderiv_eq]
  let product (i : Fin 4) (y : X) := (d f i ∘ g) y * d (key g i) k y
  change d (fun y => ∑ i : Fin 4, product i y) l x = _
  rw [d_sum (f := product) (fun i => ((hfd i).comp x hgDiff).mul (hkd i)) l]
  have hp (i : Fin 4) :
      d (product i) l x = (∑ j : Fin 4, (d (key g i) k x * d (key g j) l x) * dd f i j (g x)) +
        dd (key g i) k l x * d f i (g x) := by
    have he := d_mul ((hfd i).comp x hgDiff) (hkd i) l
    rw [d_comp (hfd i) hgDiff] at he
    change d (product i) l x = _ at he
    have hS : d (key g i) k x * (∑ j : Fin 4, dd f i j (g x) * d (key g j) l x) =
        ∑ j : Fin 4, (d (key g i) k x * d (key g j) l x) * dd f i j (g x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    change d f i (g x) * dd (key g i) k l x +
      d (key g i) k x * (∑ j : Fin 4, dd f i j (g x) * d (key g j) l x) = _
    rw [hS]
    ring
  simp only [hp, Finset.sum_add_distrib]

private def cross (O : Iso) (a : X → ℝ) (i : Fin 4) (z : X) : ℝ :=
  ∑ j : Fin 4, (alpha O z i j + alpha O z j i) * d a j z

private theorem LB_product {O : Iso} {a g : X → ℝ} {z : X}
    (ha : ContDiffAt ℝ 2 a z) (hg : ContDiffAt ℝ 2 g z) :
    LB O (fun x => a x * g x) z = a z * LB O g z + LB O a z * g z +
      ∑ i : Fin 4, cross O a i z * d g i z := by
  have hH :
      (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * dd (fun x => a x * g x) i j z) =
        (∑ i : Fin 4, ∑ j : Fin 4,
          ((a z * (alpha O z i j * dd g i j z) + (alpha O z i j * dd a i j z) * g z) +
            (alpha O z i j * (d a j z * d g i z) + alpha O z i j * (d a i z * d g j z)))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [dd_mul ha hg]
    ring
  have hC :
      (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * (d a i z * d g j z)) =
      ∑ i : Fin 4, ∑ j : Fin 4, alpha O z j i * (d a j z * d g i z) := Finset.sum_comm
  have hSum : (∑ i : Fin 4, cross O a i z * d g i z) =
      (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * (d a j z * d g i z)) +
      ∑ i : Fin 4, ∑ j : Fin 4, alpha O z j i * (d a j z * d g i z) := by
    unfold cross
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)
  have hL : (∑ i : Fin 4, beta O i z * d (fun x => a x * g x) i z) =
      (∑ i : Fin 4, (a z * (beta O i z * d g i z) + (beta O i z * d a i z) * g z)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [d_mul (ha.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    ring
  unfold LB
  rw [hH, hL, hSum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hC]
  ring

private theorem finite_bound {ι : Type*} [Fintype ι] {K : Set X} (hK : IsCompact K)
    {f : ι → X → ℝ} (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ M > (0 : ℝ), ∀ i x, x ∈ K → ‖f i x‖ ≤ M := by
  have he (i : ι) : ∃ c, ∀ x ∈ K, ‖f i x‖ ≤ c := hK.exists_bound_of_continuousOn (hf i)
  choose c hc using he
  let M : ℝ := 1 + ∑ i : ι, |c i|
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro i x hx
  have hle : |c i| ≤ ∑ j : ι, |c j| :=
    Finset.single_le_sum (f := fun j : ι => |c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  calc
    ‖f i x‖ ≤ |c i| := (hc i x hx).trans (le_abs_self _)
    _ ≤ M := by dsimp only [M]; linarith

private theorem smooth_deriv_on {Q : Set X} (hQ : IsOpen Q) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f Q) (i : Fin 4) : ContDiffOn ℝ ∞ (d f i) Q :=
  (hf.fderiv_of_isOpen hQ (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem key_smooth_on {Q : Set X} {g : X → X} (hg : ContDiffOn ℝ ∞ g Q) (i : Fin 4) :
    ContDiffOn ℝ ∞ (key g i) Q := by
  rw [key_eq]
  exact (coord i).contDiff.comp_contDiffOn hg

private theorem d_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (d f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem compact_jets {p : ℝ} {v : X → ℝ} (hv : ContDiff ℝ 2 v) (hK : HasCompactSupport v) :
    (∀ i, MemLp (d v i) (ep p) μP) ∧ (∀ i j, MemLp (dd v i j) (ep p) μP) := by
  have hds (i : Fin 4) : ContDiff ℝ 1 (d v i) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdc (i : Fin 4) : HasCompactSupport (d v i) := hK.fderiv_apply ℝ (b i)
  refine ⟨fun i => (hds i).continuous.memLp_of_hasCompactSupport (hdc i), ?_⟩
  intro i j
  exact (((hds i).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hdc i).fderiv_apply ℝ (b j))

private theorem support_LB {O : Iso} {v : X → ℝ} :
    Function.support (LB O v) ⊆ tsupport v := by
  intro z hz
  by_contra hn
  change LB O v z ≠ 0 at hz
  have hD (i) : d v i z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_apply_subset ℝ (b i) h))
  have hDD (i j) : dd v i j z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hn (tsupport_fderiv_apply_subset ℝ (b i) (tsupport_fderiv_apply_subset ℝ (b j) h)))
  exact hz (by simp only [LB, hD, hDD, mul_zero, Finset.sum_const_zero, add_zero])

private theorem norm_sum_norms {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p)
    {ι : Type*} [Fintype ι] {f : ι → X → ℝ} (hf : ∀ i, MemLp (f i) (ep p) ν) :
    MemLp (fun x => ∑ i : ι, ‖f i x‖) (ep p) ν ∧
      normP p ν (fun x => ∑ i : ι, ‖f i x‖) ≤ ∑ i : ι, normP p ν (f i) := by
  refine ⟨memLp_finsetSum _ fun i _ => (hf i).norm, ?_⟩
  exact (norm_sum hp _ fun i _ => (hf i).norm).trans_eq
    (Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (eLpNorm_norm (f i) (hf i).aestronglyMeasurable))

private theorem norm_dot {ι : Type*} [Fintype ι] {a x : ι → ℝ} {M : ℝ}
    (h : ∀ i, ‖a i‖ ≤ M) :
    ‖∑ i : ι, a i * x i‖ ≤ M * ∑ i : ι, ‖x i‖ := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

private theorem norm_dot₂ {a x : Fin 4 → Fin 4 → ℝ} {M : ℝ}
    (h : ∀ i j, ‖a i j‖ ≤ M) :
    ‖∑ i : Fin 4, ∑ j : Fin 4, a i j * x i j‖ ≤ M * ∑ i : Fin 4, ∑ j : Fin 4, ‖x i j‖ := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_dot (h i))

private theorem norm_component {a x M : ℝ} (h : ‖a‖ ≤ M) : ‖a * x‖ ≤ M * ‖x‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem pull_at {O : Iso} (h : Chart O) {u : X → ℝ} (hu : ContDiffOn ℝ 2 u C)
    {z : X} (hz : z ∈ U) (hp : z ∈ Ppos) : ContDiffAt ℝ 2 (u ∘ F O) z := by
  have hb : F O z ∈ B := (h.ballF z hz).2 hp
  exact ((hu.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hb)).comp z
    ((h.smoothF.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt (h.openU.mem_nhds hz))

private theorem pull_grad {O : Iso} (h : Chart O) {u : X → ℝ} (hu : ContDiffOn ℝ 2 u C)
    {z : X} (hz : z ∈ U) (hp : z ∈ Ppos) (i : Fin 4) :
    d (u ∘ F O) i z = ∑ j : Fin 4, d (key (F O) j) i z * dc u j (F O z) := by
  have hb : F O z ∈ B := (h.ballF z hz).2 hp
  have hu' : ContDiffAt ℝ 2 u (F O z) :=
    (hu.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hb)
  have hFo := h.smoothF.contDiffAt (h.openU.mem_nhds hz)
  rw [d_comp (hu'.differentiableAt (by norm_num)) (hFo.differentiableAt (by simp))]
  exact Finset.sum_congr rfl fun j _ => by rw [dc_interior u j hb, mul_comm]

private theorem continuous_alpha {O : Iso} (h : Chart O) (i j : Fin 4) :
    ContinuousOn (fun z => alpha O z i j) U := by
  have he : Continuous (fun A : Mat => A i j) := (continuous_apply j).comp (continuous_apply i)
  exact he.comp_continuousOn h.alphaCont

private theorem cutoff_coefficients {O : Iso} (h : Chart O) {a : X → ℝ} (ha : ContDiff ℝ ∞ a)
    (hβ : ∀ i : Fin 4, ContDiffOn ℝ ∞ (beta O i) U) {r : ℝ}
    (hKU : Metric.closedBall (0 : X) r ⊆ U) :
    ∃ M > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : X) r,
      ‖a z‖ ≤ M ∧ ‖LB O a z‖ ≤ M ∧ (∀ i : Fin 4, ‖d a i z‖ ≤ M) ∧
      (∀ i : Fin 4, ‖cross O a i z‖ ≤ M) ∧ ∀ i j : Fin 4, ‖d (key (F O) i) j z‖ ≤ M := by
  have hLB : ContinuousOn (LB O a) U := by
    unfold LB
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (continuous_alpha h i j).mul (d_smooth (d_smooth ha i) j).continuous.continuousOn).add
      (continuousOn_finsetSum _ fun i _ => (hβ i).continuousOn.mul
        (d_smooth ha i).continuous.continuousOn)
  have hCross (i : Fin 4) : ContinuousOn (cross O a i) U := by
    unfold cross
    exact continuousOn_finsetSum _ fun j _ => ((continuous_alpha h i j).add
      (continuous_alpha h j i)).mul (d_smooth ha j).continuous.continuousOn
  let c : Bool ⊕ (Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 × Fin 4))) → X → ℝ :=
    Sum.elim (fun i => if i then a else LB O a)
      (Sum.elim (d a) (Sum.elim (cross O a) (fun ij => d (key (F O) ij.1) ij.2)))
  have hc (i) : ContinuousOn (c i) U := by
    rcases i with i | i
    · cases i
      · exact hLB
      · exact ha.continuous.continuousOn
    · rcases i with i | i
      · exact (d_smooth ha i).continuous.continuousOn
      · rcases i with i | ⟨i, j⟩
        · exact hCross i
        · exact (smooth_deriv_on h.openU (key_smooth_on h.smoothF i) j).continuousOn
  obtain ⟨M, hM, hBnd⟩ := finite_bound (isCompact_closedBall (0 : X) r) (fun i => (hc i).mono hKU)
  exact ⟨M, hM, fun z hz => ⟨hBnd (.inl true) z hz, hBnd (.inl false) z hz,
    fun i => hBnd (.inr (.inl i)) z hz, fun i => hBnd (.inr (.inr (.inl i))) z hz,
    fun i j => hBnd (.inr (.inr (.inr (i, j)))) z hz⟩⟩

private theorem abs_sum_pair {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p)
    {a c : X → ℝ} (ha : MemLp a (ep p) ν) (hc : MemLp c (ep p) ν)
    {f : Fin 4 → X → ℝ} (hf : ∀ i, MemLp (f i) (ep p) ν) :
    let Y : X → ℝ := fun x => ‖a x‖ + ‖c x‖ + ∑ i : Fin 4, ‖f i x‖;
    MemLp Y (ep p) ν ∧
      normP p ν Y ≤ normP p ν a + normP p ν c + ∑ i : Fin 4, normP p ν (f i) := by
  intro Y
  obtain ⟨hS, hnS⟩ := norm_sum_norms hp hf
  let na : X → ℝ := fun x => ‖a x‖
  let nc : X → ℝ := fun x => ‖c x‖
  let s : X → ℝ := fun x => ∑ i : Fin 4, ‖f i x‖
  have hna : normP p ν na = normP p ν a :=
    congrArg ENNReal.toReal (eLpNorm_norm a ha.aestronglyMeasurable)
  have hnc : normP p ν nc = normP p ν c :=
    congrArg ENNReal.toReal (eLpNorm_norm c hc.aestronglyMeasurable)
  refine ⟨(ha.norm.add hc.norm).add hS, ?_⟩
  change normP p ν (na + nc + s) ≤ _
  exact (norm_add hp (ha.norm.add hc.norm) hS).trans
    (add_le_add ((norm_add hp ha.norm hc.norm).trans_eq (congrArg₂ (· + ·) hna hnc)) hnS)

private theorem cutoff_point_bounds {O : Iso} (h : Chart O) {a u v : X → ℝ} {r M : ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiffOn ℝ 2 u C) (hM : 0 ≤ M)
    (hRU : Metric.closedBall (0 : X) r ⊆ U)
    (hSame : EqOn v (fun z => a z * u (F O z)) P)
    (hStrong : EqOn ((lap u) ∘ F O) (LB O (u ∘ F O)) (Metric.ball (0 : X) r ∩ Ppos))
    (hC : ∀ z ∈ Metric.closedBall (0 : X) r,
      ‖a z‖ ≤ M ∧ ‖LB O a z‖ ≤ M ∧ (∀ i : Fin 4, ‖d a i z‖ ≤ M) ∧
      (∀ i : Fin 4, ‖cross O a i z‖ ≤ M) ∧ ∀ i j : Fin 4, ‖d (key (F O) i) j z‖ ≤ M)
    {z : X} (hz : z ∈ Metric.ball (0 : X) r ∩ Ppos) :
    let T := ‖lapC u (F O z)‖ + ‖u (F O z)‖ + ∑ i : Fin 4, ‖dc u i (F O z)‖;
    ‖LB O v z‖ ≤ (1 + M + 4 * M ^ 2) * T ∧
      ∀ i : Fin 4, ‖d v i z‖ ≤ (1 + M + 4 * M ^ 2) * T := by
  intro T
  let W := Metric.ball (0 : X) r ∩ Ppos
  let g := u ∘ F O
  let Av : X → ℝ := fun y => a y * g y
  have hW : IsOpen W := Metric.isOpen_ball.inter open_positive
  have hzK := Metric.ball_subset_closedBall hz.1
  have hzU := hRU hzK
  have hPos : z ∈ Ppos := hz.2
  have he : EqOn v Av W := hSame.mono fun y hy => show 0 ≤ t y from le_of_lt (show 0 < t y from hy.2)
  have heD (i : Fin 4) := open_d_eq hW he i
  have heDD (i j : Fin 4) := open_d_eq hW (heD i) j
  have hLv : LB O v z = LB O Av z := by
    unfold LB
    have H (i j : Fin 4) : dd v i j z = dd Av i j z := heDD i j hz
    have D (i : Fin 4) : d v i z = d Av i z := heD i hz
    simp only [H, D]
  have hg := pull_at h hu hzU hPos
  have ha₂ : ContDiffAt ℝ 2 a z := (ha.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
  have hLap : LB O g z = lapC u (F O z) :=
    (hStrong hz).symm.trans (lap_interior u ((h.ballF z hzU).2 hPos)).symm
  obtain ⟨haB, hLB, hDa, hCross, hDF⟩ := hC z hzK
  let D := ∑ i : Fin 4, ‖dc u i (F O z)‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hG (i : Fin 4) : ‖d g i z‖ ≤ M * D := by
    change ‖d (u ∘ F O) i z‖ ≤ _
    rw [pull_grad h hu hzU hPos i]
    exact norm_dot (fun j => hDF j i)
  have hc : ‖∑ i : Fin 4, cross O a i z * d g i z‖ ≤ (4 * M ^ 2) * D := by
    calc
      _ ≤ M * ∑ i : Fin 4, ‖d g i z‖ := norm_dot hCross
      _ ≤ M * ∑ _ : Fin 4, (M * D) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hG i) hM
      _ = _ := by simp; ring
  have hT : T = ‖lapC u (F O z)‖ + ‖u (F O z)‖ + D := rfl
  constructor
  · rw [hLv]
    change ‖LB O (fun y => a y * g y) z‖ ≤ _
    rw [LB_product ha₂ hg, hLap]
    have hb := (norm_add_le (a z * lapC u (F O z) + LB O a z * g z)
      (∑ i : Fin 4, cross O a i z * d g i z)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_component haB) (norm_component hLB))) hc)
    refine hb.trans ?_
    change M * ‖lapC u (F O z)‖ + M * ‖u (F O z)‖ + 4 * M ^ 2 * D ≤ _
    rw [hT]
    nlinarith only [norm_nonneg (lapC u (F O z)), norm_nonneg (u (F O z)), hD, hM,
      mul_nonneg hM hD, mul_nonneg (sq_nonneg M) (norm_nonneg (lapC u (F O z))),
      mul_nonneg (sq_nonneg M) (norm_nonneg (u (F O z)))]
  · intro i
    rw [heD i hz]
    change ‖d (fun y => a y * g y) i z‖ ≤ _
    rw [d_mul (ha₂.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    have hDa' : ‖g z * d a i z‖ ≤ M * ‖g z‖ := by rw [mul_comm]; exact norm_component (hDa i)
    have hb := (norm_add_le _ _).trans
      (add_le_add ((norm_component haB).trans (mul_le_mul_of_nonneg_left (hG i) hM)) hDa')
    refine hb.trans ?_
    change M * (M * D) + M * ‖u (F O z)‖ ≤ _
    rw [hT]
    nlinarith only [norm_nonneg (lapC u (F O z)), norm_nonneg (u (F O z)), hD, hM,
      mul_nonneg hM hD, mul_nonneg hM (norm_nonneg (lapC u (F O z))),
      mul_nonneg (sq_nonneg M) hD,
      mul_nonneg (sq_nonneg M) (norm_nonneg (lapC u (F O z))),
      mul_nonneg (sq_nonneg M) (norm_nonneg (u (F O z)))]

private theorem cutoff_norm_bound {O : Iso} (h : Chart O) {p r l L M : ℝ} (hp : 2 < p)
    (hRU : Metric.closedBall (0 : X) r ⊆ U) (hl : 0 < l) (hL : 0 < L)
    (hJac : ∀ z ∈ Metric.closedBall (0 : X) r, l ≤ jac O z ∧ jac O z ≤ L)
    {a u v : X → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiffOn ℝ 2 u C) (hM : 0 ≤ M)
    (hv : ContDiff ℝ 2 v) (hvK : HasCompactSupport v) (hvS : tsupport v ⊆ Metric.ball (0 : X) r)
    (hLB : MemLp (LB O v) (ep p) μP)
    (hSame : EqOn v (fun z => a z * u (F O z)) P)
    (hStrong : EqOn ((lap u) ∘ F O) (LB O (u ∘ F O)) (Metric.ball (0 : X) r ∩ Ppos))
    (hC : ∀ z ∈ Metric.closedBall (0 : X) r,
      ‖a z‖ ≤ M ∧ ‖LB O a z‖ ≤ M ∧ (∀ i : Fin 4, ‖d a i z‖ ≤ M) ∧
      (∀ i : Fin 4, ‖cross O a i z‖ ≤ M) ∧ ∀ i j : Fin 4, ‖d (key (F O) i) j z‖ ≤ M) :
    let A := (1 + M + 4 * M ^ 2) * (1 / l) ^ (1 / p);
    let N := normP p μ (lapC u) + normP p μ u + ∑ i : Fin 4, normP p μ (dc u i);
    normP p μP (LB O v) ≤ A * N ∧ ∀ i : Fin 4, normP p μP (d v i) ≤ A * N := by
  intro A N
  let W := Metric.ball (0 : X) r ∩ Ppos
  let ν := vol.restrict W
  let ν' := vol.restrict (F O '' W)
  let invJacFactor := (1 / l) ^ (1 / p)
  let K := 1 + M + 4 * M ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hinvJacFactor : 0 ≤ invJacFactor := by dsimp only [invJacFactor]; positivity
  have hp₁ : 1 ≤ ep p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  have hW : IsOpen W := Metric.isOpen_ball.inter open_positive
  have hWK : W ⊆ Metric.closedBall (0 : X) r := fun _ hw => Metric.ball_subset_closedBall hw.1
  have hνB : ν' ≤ μ := Measure.restrict_mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact (h.ballF z (hRU (hWK hz))).2 hz.2) le_rfl
  have hRead {g : X → ℝ} (hg : ContinuousOn g C) :
      MemLp (g ∘ F O) (ep p) ν ∧ normP p ν (g ∘ F O) ≤ invJacFactor * normP p μ g := by
    obtain ⟨_, hMem, hle, _⟩ := chart_norms (by linarith : 0 < p)
      h hRU hl hL hJac hW hWK inter_subset_right hg
    exact ⟨hMem, hle.trans (mul_le_mul_of_nonneg_left (norm_mono_measure hνB (physical_lp hg)) hinvJacFactor)⟩
  obtain ⟨hLap, hNLap⟩ := hRead (lapC_cont hu)
  obtain ⟨hU, hNU⟩ := hRead hu.continuousOn
  have hd (i : Fin 4) := hRead (dc_smooth hu i).continuousOn
  let T : X → ℝ := fun z =>
    ‖lapC u (F O z)‖ + ‖u (F O z)‖ + ∑ i : Fin 4, ‖dc u i (F O z)‖
  obtain ⟨hT, hNT⟩ := abs_sum_pair hp₁ hLap hU (fun i => (hd i).1)
  have hTN : normP p ν T ≤ invJacFactor * N := by
    refine hNT.trans ?_
    have hSum : (∑ i : Fin 4, normP p ν ((dc u i) ∘ F O)) ≤
        ∑ i : Fin 4, invJacFactor * normP p μ (dc u i) :=
      Finset.sum_le_sum fun i _ => (hd i).2
    have hlv := add_le_add (add_le_add hNLap hNU) hSum
    exact hlv.trans_eq (by
      dsimp only [N]
      rw [mul_add invJacFactor (normP p μ (lapC u) + normP p μ u)
        (∑ i : Fin 4, normP p μ (dc u i)),
        mul_add invJacFactor (normP p μ (lapC u)) (normP p μ u), Finset.mul_sum])
  have hνP : ν ≤ μP := Measure.restrict_mono
    (fun z hz => show 0 ≤ t z from le_of_lt (show 0 < t z from hz.2)) le_rfl
  have hDV := (compact_jets (p := p) hv hvK).1
  have hPt (z : X) (hz : z ∈ W) := cutoff_point_bounds h ha hu hM hRU hSame hStrong hC hz
  have hTNorm (z : X) : ‖T z‖ = T z := by
    apply Real.norm_of_nonneg
    change 0 ≤ ‖lapC u (F O z)‖ + ‖u (F O z)‖ + ∑ i : Fin 4, ‖dc u i (F O z)‖
    positivity
  have hnLB : normP p ν (LB O v) ≤ K * normP p ν T := by
    apply norm_majorant hK (hLB.mono_measure hνP) hT
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    change ‖LB O v z‖ ≤ K * ‖T z‖
    rw [hTNorm z]
    exact (hPt z hz).1
  have hnDV (i : Fin 4) : normP p ν (d v i) ≤ K * normP p ν T := by
    apply norm_majorant hK ((hDV i).mono_measure hνP) hT
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    change ‖d v i z‖ ≤ K * ‖T z‖
    rw [hTNorm z]
    exact (hPt z hz).2 i
  have hTFin : K * normP p ν T ≤ A * N :=
    (mul_le_mul_of_nonneg_left hTN hK).trans_eq (mul_assoc K invJacFactor N).symm
  refine ⟨?_, ?_⟩
  · rw [norm_half_support hLB (support_LB.trans hvS)]
    exact hnLB.trans hTFin
  · intro i
    have hDi : Function.support (d v i) ⊆ Metric.ball (0 : X) r :=
      subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (b i)).trans hvS)
    rw [norm_half_support (hDV i) hDi]
    exact (hnDV i).trans hTFin

private theorem reverse_coefficients {O : Iso} (h : Chart O) {r : ℝ}
    (hKU : Metric.closedBall (0 : X) r ⊆ U) :
    ∃ M > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : X) r,
      (∀ i k : Fin 4, ‖d (key (J O) i) k (F O z)‖ ≤ M) ∧
      ∀ i k l : Fin 4, ‖dd (key (J O) i) k l (F O z)‖ ≤ M := by
  let f : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4) → X → ℝ := Sum.elim
    (fun ij => (d (key (J O) ij.1) ij.2) ∘ F O)
    (fun ij => (dd (key (J O) ij.1) ij.2.1 ij.2.2) ∘ F O)
  have hJd (i k : Fin 4) : ContDiffOn ℝ ∞ (d (key (J O) i) k) (V O) :=
    smooth_deriv_on h.openV (key_smooth_on h.smoothJ i) k
  have hf (i) : ContinuousOn (f i) U := by
    rcases i with ⟨i, k⟩ | ⟨i, k, l⟩
    · exact (hJd i k).continuousOn.comp h.smoothF.continuousOn h.mapF
    · exact (smooth_deriv_on h.openV (hJd i k) l).continuousOn.comp h.smoothF.continuousOn h.mapF
  obtain ⟨M, hM, hm⟩ := finite_bound (isCompact_closedBall (0 : X) r) (fun i => (hf i).mono hKU)
  exact ⟨M, hM, fun z hz => ⟨fun i k => hm (.inl (i, k)) z hz,
    fun i k l => hm (.inr (i, k, l)) z hz⟩⟩

private theorem return_hessian {O : Iso} (h : Chart O) {p r l L M : ℝ} (hp : 2 < p)
    (hRU : Metric.closedBall (0 : X) r ⊆ U)
    (hl : 0 < l) (hL : 0 < L)
    (hJac : ∀ z ∈ Metric.closedBall (0 : X) r, l ≤ jac O z ∧ jac O z ≤ L)
    {Q : Set X} (hQ : IsOpen Q) (hQK : Q ⊆ Metric.closedBall (0 : X) r) (hQP : Q ⊆ Ppos)
    (hM : 0 ≤ M) (hB : ∀ z ∈ Metric.closedBall (0 : X) r,
      (∀ i k : Fin 4, ‖d (key (J O) i) k (F O z)‖ ≤ M) ∧
      ∀ i k l : Fin 4, ‖dd (key (J O) i) k l (F O z)‖ ≤ M)
    {u v : X → ℝ} (hu : ContDiffOn ℝ 2 u C) (hv : ContDiff ℝ 2 v) (hvK : HasCompactSupport v)
    (hSame : EqOn v (u ∘ F O) Q) :
    let ν' := vol.restrict (F O '' Q);
    (∀ i j : Fin 4, MemLp (ddc u i j) (ep p) ν') ∧
      ∀ i j : Fin 4, normP p ν' (ddc u i j) ≤
        (L ^ (1 / p) * (1 + M + M ^ 2)) *
          ((∑ k : Fin 4, ∑ q : Fin 4, normP p μP (dd v k q)) +
            ∑ k : Fin 4, normP p μP (d v k)) := by
  intro ν'
  let ν := vol.restrict Q
  let K := 1 + M + M ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hp₁ : 1 ≤ ep p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  have hνP : ν ≤ μP := Measure.restrict_mono
    (fun z hz => show 0 ≤ t z from le_of_lt (show 0 < t z from hQP hz)) le_rfl
  let R₂ (i : Fin 4) (z : X) := ∑ j : Fin 4, ‖dd v i j z‖
  let R₁ (z : X) := ∑ i : Fin 4, ‖d v i z‖
  let R (z : X) := (∑ i : Fin 4, R₂ i z) + R₁ z
  obtain ⟨hD, hDD⟩ := compact_jets (p := p) hv hvK
  have hR₂ (i : Fin 4) := norm_sum_norms hp₁ (ν := ν) (fun j => (hDD i j).mono_measure hνP)
  obtain ⟨hR₁, hnR₁⟩ := norm_sum_norms hp₁ (ν := ν) (fun i => (hD i).mono_measure hνP)
  have hS₂ : MemLp (fun z => ∑ i : Fin 4, R₂ i z) (ep p) ν :=
    memLp_finsetSum _ fun i _ => (hR₂ i).1
  have hR : MemLp R (ep p) ν := hS₂.add hR₁
  have hnR :
      normP p ν R ≤ (∑ k : Fin 4, ∑ q : Fin 4, normP p μP (dd v k q)) +
        ∑ k : Fin 4, normP p μP (d v k) := by
    refine (norm_add hp₁ hS₂ hR₁).trans ?_
    apply add_le_add
    · refine (norm_sum hp₁ _ (fun i _ => (hR₂ i).1)).trans ?_
      exact Finset.sum_le_sum fun i _ => (hR₂ i).2.trans
        (Finset.sum_le_sum fun j _ => norm_mono_measure hνP (hDD i j))
    · exact hnR₁.trans (Finset.sum_le_sum fun i _ => norm_mono_measure hνP (hD i))
  have hQU := hQK.trans hRU
  have hO : IsOpen (F O '' Q) := q_image h hQ hQU
  have hRead : EqOn u (v ∘ J O) (F O '' Q) := by
    rintro x ⟨z, hz, rfl⟩
    change u (F O z) = v (J O (F O z))
    rw [h.invF z (hQU hz)]
    exact (hSame hz).symm
  have hEq (i j : Fin 4) {z : X} (hz : z ∈ Q) :
      ddc u i j (F O z) =
        (∑ k : Fin 4, ∑ l : Fin 4,
          (d (key (J O) k) i (F O z) * d (key (J O) l) j (F O z)) * dd v k l z) +
        ∑ k : Fin 4, dd (key (J O) k) i j (F O z) * d v k z := by
    have hzU := hQU hz
    have h₁ := ddc_interior u i j ((h.ballF z hzU).2 (hQP hz))
    have h₂ := open_d_eq hO (open_d_eq hO hRead i) j (mem_image_of_mem (F O) hz)
    have hj : ContDiffAt ℝ 2 (J O) (F O z) :=
      (h.smoothJ.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
        (h.openV.mem_nhds (h.mapF hzU))
    have hh := dd_comp (hv.contDiffAt (x := J O (F O z))) hj i j
    rw [h.invF z hzU] at hh
    exact h₁.trans (h₂.trans hh)
  have hbound (i j : Fin 4) {z : X} (hz : z ∈ Q) :
      ‖ddc u i j (F O z)‖ ≤ K * ‖R z‖ := by
    rw [hEq i j hz]
    have hcd : 0 ≤ ∑ k : Fin 4, R₂ k z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hc₁ : 0 ≤ R₁ z := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hRp : 0 ≤ R z := add_nonneg hcd hc₁
    obtain ⟨hF, hS⟩ := hB z (hQK hz)
    have hc (k l : Fin 4) :
        ‖d (key (J O) k) i (F O z) * d (key (J O) l) j (F O z)‖ ≤ M ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (hF k i) (hF l j) (norm_nonneg _) hM
    have h1 := norm_dot₂ (x := fun k l => dd v k l z) hc
    have h2 := norm_dot (x := fun k => d v k z) (fun k => hS k i j)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [Real.norm_of_nonneg hRp]
    change M ^ 2 * (∑ k : Fin 4, R₂ k z) + M * R₁ z ≤ K * R z
    dsimp only [K, R]
    nlinarith only [hcd, hc₁, mul_nonneg hM hcd, mul_nonneg (sq_nonneg M) hc₁]
  have hj (i j : Fin 4) := chart_norms (by linarith : 0 < p) h hRU hl hL hJac hQ hQK hQP (ddc_cont hu i j)
  refine ⟨fun i j => (hj i j).1, ?_⟩
  intro i j
  have hg : MemLp ((ddc u i j) ∘ F O) (ep p) ν := (hj i j).2.1
  have hcmp : normP p ν ((ddc u i j) ∘ F O) ≤ K * normP p ν R := by
    apply norm_majorant hK hg hR
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hbound i j hz
  have hLroot : 0 ≤ L ^ (1 / p) := Real.rpow_nonneg hL.le _
  exact (hj i j).2.2.2.trans ((mul_le_mul_of_nonneg_left
    (hcmp.trans (mul_le_mul_of_nonneg_left hnR hK)) hLroot).trans_eq ((mul_assoc _ _ _).symm))

set_option linter.unusedVariables false in
theorem same_original_neumann_value_has_its_lp_hessian_on_the_actual_normal_collar :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let J := fun (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) =>
    tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let C := Metric.closedBall (0 : E4) 1;
  let sph := ↥S;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let d2 := fun (u : E4 → ℝ) (i j : Fin 4) => dc (dc u i) j;
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, d2 u i i x;
  let μ := (volume : Measure E4).restrict B;
  ∀ p : ℝ, 2 < p →
    let ep := ENNReal.ofReal p;
    let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E4) r ⊆ U ∧
      ∀ O : E4 ≃ₗᵢ[ℝ] E4,
        let Q := Metric.ball (0 : E4) (r/4) ∩ {z : E4 | 0 < t z};
        let Ω := F O '' Q;
        let μΩ := (volume : Measure E4).restrict Ω;
        let NO := fun f : E4 → ℝ => (eLpNorm f ep μΩ).toReal;
        IsOpen Ω ∧ Ω ⊆ B ∧
        ∃ A > (0 : ℝ), ∀ u : E4 → ℝ, ContDiffOn ℝ 2 u C →
          (∀ θ : sph, fderivWithin ℝ u C (θ : E4) (θ : E4) = 0) →
          (∀ i j : Fin 4, MemLp (d2 u i j) ep μΩ) ∧
          (∑ i : Fin 4, ∑ j : Fin 4, NO (d2 u i j)) ≤
            A * (N (lap u) + N u + ∑ i : Fin 4, N (dc u i)) := by
  dsimp only
  intro p hp
  have hGenuine :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  dsimp only at hGenuine
  obtain ⟨hU, _, hGeom, _⟩ := hGenuine
  have hEstimate :=
    OriginalSphereNormalCollarHasItsActualStrongFrozenEstimate.same_normal_collar_has_literal_strong_laplacian_and_its_small_patch_estimate
  dsimp only at hEstimate
  obtain ⟨r, hr, hrU, hFlat⟩ := hEstimate p hp
  obtain ⟨a, ha, haS, haOne, haN⟩ := cutoff_family hr
  refine ⟨r, hr, hrU, ?_⟩
  intro O
  obtain ⟨hV, hF, hJ, hFV, _, hJF, hFJ, hGRead, _, hG, hAlpha, _, hVol⟩ := hGeom O
  have hChart : Chart O := by
    refine ⟨hU, hV, hF, hJ, hFV, hJF, hFJ, ?_, ?_, ?_, ?_, ?_, hAlpha, hVol⟩
    · intro z hz
      exact (hGRead z hz).2.2.1
    · intro z hz
      exact (hGRead z hz).2.2.2.1
    · intro z hz
      exact (hGRead z hz).2.2.2.2.1
    · intro z hz
      exact Real.sqrt_pos_of_pos (hGRead z hz).2.2.2.2.2.2.2.1
    · have hd : Continuous (fun A : Mat => Matrix.det A) := by
        classical
        simp only [Matrix.det_apply']
        exact continuous_finsetSum _ fun e _ => continuous_const.mul
          (continuous_finsetProd _ fun j _ => (continuous_apply j).comp (continuous_apply (e j)))
      exact (Real.continuous_sqrt.comp hd).comp_continuousOn hG
  obtain ⟨hBeta, hStrong, Hflat, hHflat, hFlat⟩ := hFlat O
  obtain ⟨l, L, hl, hL, hJL⟩ := jac_bounds hChart hr hrU
  obtain ⟨M, hM, hCoeff⟩ := cutoff_coefficients hChart ha hBeta hrU
  obtain ⟨M', hM', hBack⟩ := reverse_coefficients hChart hrU
  let Q := Metric.ball (0 : X) (r / 4) ∩ Ppos
  have hQ : IsOpen Q := Metric.isOpen_ball.inter open_positive
  have hQK : Q ⊆ Metric.closedBall (0 : X) r := fun _ hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : r / 4 ≤ r) hz.1)
  have hQsmall : Q ⊆ Metric.ball (0 : X) (r / 2) := fun _ hz =>
    Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hz.1
  have hQU := hQK.trans hrU
  have hQP : Q ⊆ Ppos := inter_subset_right
  have hΩB : F O '' Q ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hChart.ballF z (hQU hz)).2 hz.2
  let A₀ := (1 + M + 4 * M ^ 2) * (1 / l) ^ (1 / p)
  let A₁ := L ^ (1 / p) * (1 + M' + M' ^ 2)
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  let A := 16 * A₁ * (5 * Hflat + 4) * A₀
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨q_image hChart hQ hQU, hΩB, A, hA, ?_⟩
  intro u hu huN
  let v : X → ℝ := extendEven (fun z => a z * u (F O z))
  obtain ⟨hv, hvK, hvS, hSame, hVNormal⟩ := extend_cutoff hChart hr ha haS hrU haN hu huN
  obtain ⟨hLbv, _, hFv⟩ := hFlat v hv hvK hvS hVNormal
  obtain ⟨hLbV, hDv⟩ :=
    cutoff_norm_bound hChart hp hrU hl hL hJL ha hu hM.le hv hvK hvS hLbv hSame (hStrong u hu) hCoeff
  have hSameSmall : EqOn v (u ∘ F O) Q := by
    intro z hz
    have hpz : z ∈ P := show 0 ≤ t z from le_of_lt (show 0 < t z from hz.2)
    have hVeq : v z = a z * u (F O z) := hSame hpz
    rw [hVeq, haOne (hQsmall hz), one_mul]
    rfl
  obtain ⟨hMem, hRet⟩ :=
    return_hessian hChart hp hrU hl hL hJL hQ hQK hQP hM'.le hBack hu hv hvK hSameSmall
  let N := normP p μ (lapC u) + normP p μ u + ∑ i : Fin 4, normP p μ (dc u i)
  let H₂ := ∑ i : Fin 4, ∑ j : Fin 4, normP p μP (dd v i j)
  let H₁ := ∑ i : Fin 4, normP p μP (d v i)
  have hFirst : H₁ ≤ 4 * (A₀ * N) := by
    calc
      _ ≤ ∑ _ : Fin 4, A₀ * N := Finset.sum_le_sum fun i _ => hDv i
      _ = _ := by simp
  have hTotal : H₂ + H₁ ≤ (5 * Hflat + 4) * (A₀ * N) := by
    calc
      _ ≤ Hflat * (normP p μP (LB O v) + H₁) + H₁ := add_le_add hFv le_rfl
      _ ≤ Hflat * (A₀ * N + 4 * (A₀ * N)) + 4 * (A₀ * N) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hLbV hFirst) hHflat.le) hFirst
      _ = _ := by ring
  refine ⟨hMem, ?_⟩
  let ν' := vol.restrict (F O '' Q)
  change (∑ i : Fin 4, ∑ j : Fin 4, normP p ν' (ddc u i j)) ≤ A * N
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, A₁ * ((5 * Hflat + 4) * (A₀ * N)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (hRet i j).trans (mul_le_mul_of_nonneg_left hTotal hA₁.le)
    _ = A * N := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
      ring

run_cmd recordBoundary "SAME_PHYSICAL_COLLAR_HESSIAN_BOUND"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannPhysicalCollarHasItsActualLocalHessianLpEstimate
