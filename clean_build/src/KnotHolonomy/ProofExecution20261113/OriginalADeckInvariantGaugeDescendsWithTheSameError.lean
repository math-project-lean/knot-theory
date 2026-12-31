import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge
import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open MeasureTheory
open scoped ENNReal
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private Raw Smooth D Read from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private spin δ unitarity star_sm spin_sm spin_grad spin_mul spin_un spin_norm spin_sub from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Frame Frame.G Frame.D Frame.π Frame.unit Frame.inv Frame.pullback
  Frame.gs Frame.smooth from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private E e AM U μ size Radius Radius.cont Radius.ae Radius.sm Radius.slope Radius.tube
  small_cut from
  KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalADeckInvariantGaugeDescendsWithTheSameError

universe u

private abbrev K₁ := Metric.closedBall (0 : E) 1

private structure Punctured {Γ : Type u} (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2)
    (r : E → ℝ) (A : AM) : Prop where
  invariant : ∀ i x, r (O i x) = r x
  regular : ∀ x, ‖x‖ < 2 → 0 < r x →
    ContDiffAt ℝ 1 A x ∧ (∀ v : E, A x v ∈ su2) ∧
    ∀ i v, A (O i x) (O i v) = (τ i : Matrix2) * A x v * ((τ i)⁻¹ : SU2).val
  bounded : ∃ R : ℝ, ∀ x ∈ U, 0 < r x → ‖A x‖ ≤ R

private def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

private def cut (r : E → ℝ) (f : ℝ → ℝ) (A : AM) : AM :=
  fun x => bump (‖x‖ ^ 2) • (f (r x) • A x)

private theorem outer {x : E} (h : ¬ ‖x‖ < 2) :
    ∀ᶠ z in 𝓝 x, bump (‖z‖^2) = 0 := by
  have hh : 2 < ‖x‖^2 := by nlinarith [le_of_not_gt h]
  have hc : ContinuousAt (fun z : E => ‖z‖^2) x := continuousAt_id.norm.pow 2
  filter_upwards [hc.eventually (Ioi_mem_nhds hh)] with z hz
  exact bump.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_lt (show 2 < ‖z‖^2 from hz))

private theorem inner {x : E} (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, bump (‖z‖^2) = 1 := by
  change x ∈ Metric.ball (0 : E) 1 at hx
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  change ‖z‖^2 ≤ 1
  nlinarith [norm_nonneg z]

private theorem actual_cut {Γ : Type u} {O : Γ → E ≃ₗᵢ[ℝ] E} {τ : Γ → SU2}
    {r : E → ℝ} {A : AM} (hr : Radius r) (hA : Punctured O τ r A)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∃ s : ℝ, 0 < s ∧ ∀ t ≤ s, f t = 0) :
    ContDiff ℝ 1 (cut r f A) ∧ (∀ x v, cut r f A x v ∈ su2) ∧
      (∀ i x v, cut r f A (O i x) (O i v) =
        (τ i : Matrix2) * cut r f A x v * ((τ i)⁻¹ : SU2).val) := by
  obtain ⟨s,hs,h0⟩ := hz
  have hz₀ (x) (h : ¬ (‖x‖ < 2 ∧ 0 < r x)) :
      ∀ᶠ z in 𝓝 x, cut r f A z = 0 := by
    by_cases hx : ‖x‖ < 2
    · have hrx : r x < s := lt_of_le_of_lt (le_of_not_gt (fun hh => h ⟨hx,hh⟩)) hs
      filter_upwards [(Radius.cont hr).continuousAt.eventually (Iio_mem_nhds hrx)] with z hz
      simp [cut,h0 _ (le_of_lt hz)]
    · filter_upwards [outer hx] with z hz
      simp [cut,hz]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases hx : ‖x‖ < 2 ∧ 0 < r x
    · have hθ : ContDiffAt ℝ 1 (fun z : E => bump (‖z‖ ^ 2)) x :=
        bump.contDiffAt.comp x (contDiff_norm_sq ℝ (E := E) (n := 1)).contDiffAt
      have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
      exact hθ.smul ((hf₁.contDiffAt.comp x
        (Radius.sm hr x hx.2)).smul (hA.regular x hx.1 hx.2).1)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz₀ x hx)
  · intro x v
    let _ : LieRing Matrix2 := LieRing.ofAssociativeRing
    by_cases hx : ‖x‖ < 2 ∧ 0 < r x
    · change bump (‖x‖^2) • (f (r x) • A x v) ∈ su2.toSubmodule
      exact su2.toSubmodule.smul_mem _ (su2.toSubmodule.smul_mem _
        ((hA.regular x hx.1 hx.2).2.1 v))
    · rw [(hz₀ x hx).self_of_nhds]
      exact su2.toSubmodule.zero_mem
  · intro i x v
    by_cases hx : ‖x‖ < 2 ∧ 0 < r x
    · simp only [cut,_root_.smul_apply,LinearIsometryEquiv.norm_map,
        hA.invariant,(hA.regular x hx.1 hx.2).2.2 i v,smul_mul_assoc,mul_smul_comm]
    · have hy : ¬ (‖O i x‖ < 2 ∧ 0 < r (O i x)) := by
        simpa only [LinearIsometryEquiv.norm_map,hA.invariant] using hx
      rw [(hz₀ _ hy).self_of_nhds,(hz₀ _ hx).self_of_nhds]
      simp

private theorem same_energy (r : E → ℝ) (f : ℝ → ℝ) (A : AM) :
    (∫ x, size (cut r f A) x ^ 2 ∂μ) = (∫ x, size (fun z => f (r z) • A z) x ^ 2 ∂μ) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (s := U)
    Metric.isOpen_ball.measurableSet] with x hx
  have he : cut r f A =ᶠ[𝓝 x] fun z => f (r z) • A z := by
    filter_upwards [inner hx] with z hz
    simp [cut,hz]
  unfold size matrixFormCurvature
  rw [he.eq_of_nhds,he.fderiv_eq]

private theorem smooth_gauge_on_the_puncture :
    ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
      (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
    ∀ (r : E → ℝ) (A : AM), Radius r → Punctured O τ r A →
    ∀ (q : E → ℝ), MemLp q 2 μ → (∀ᵐ x ∂μ, size A x ≤ q x) →
    ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 μ ≤ η →
    ∃ (V : E → ℍ) (M : E → ℝ),
      (∀ x ∈ K₁, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
      (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ C * η ∧
      ∀ᵐ x ∂μ, ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (A x v)‖ ≤ M x * ‖v‖ := by
  obtain ⟨ρ,ψ,h,ε,C,hε,hC,hsel⟩ := smooth_local_gauge.{u}
  have hread : Read ρ ψ := h
  refine ⟨ρ,ψ,hread,ε/2,2*C+1,by positivity,by positivity,?_⟩
  intro Γ _ _ O τ hO hτ r A hr hA q hq hqa η hη hη' hq'
  obtain ⟨L,hL⟩ := Radius.slope hr
  obtain ⟨T,hT,hvol⟩ := Radius.tube hr
  obtain ⟨R,hR⟩ := hA.bounded
  have hreg (x : E) (hx : x ∈ U) (hx' : 0 < r x) :
      DifferentiableAt ℝ A x ∧ ‖A x‖ ≤ R := by
    have hnorm : ‖x‖ < 2 := by
      change x ∈ Metric.ball (0 : E) 1 at hx
      rw [Metric.mem_ball,dist_zero_right] at hx
      linarith
    exact ⟨(hA.regular x hnorm hx').1.differentiableAt one_ne_zero,hR x hx hx'⟩
  obtain ⟨f,m,hf,hcut,he,hm,hm',hbound⟩ :=
    small_cut r (Radius.cont hr) (Radius.ae hr) L
      (fun x hx hx' => ⟨(Radius.sm hr x hx').differentiableAt one_ne_zero,hL x hx hx'⟩)
      T hT hvol A R hreg q hq hqa ψ η hη
  obtain ⟨hs,hsu,heq⟩ := actual_cut hr hA f hf hcut
  have henergy : (∫ x, size (cut r f A) x ^ 2 ∂μ) ≤ (2*η)^2 := by
    rw [same_energy]
    exact he.trans (pow_le_pow_left₀ (add_nonneg lpNorm_nonneg hη.le) (by linarith) 2)
  obtain ⟨V,M,hV,hd,hM,hM',herr⟩ := hsel Γ O τ hO hτ (cut r f A) hs hsu heq
    (2*η) (by positivity) (by linarith) henergy
  refine ⟨V,M+m,hV,hd,hM.add hm,?_,?_⟩
  · exact (lpNorm_add_le (g := m) hM (by norm_num)).trans (by linarith)
  · filter_upwards [herr,hbound,ae_restrict_mem (μ := (volume : Measure E))
      (s := U) Metric.isOpen_ball.measurableSet] with x hx hmx hx'
    intro v
    have h1 : cut r f A x v = f (r x) • A x v := by
      simp [cut,(inner hx').self_of_nhds]
    have hv := (hV x (Metric.ball_subset_closedBall hx')).2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V x * ψ (cut r f A x v)) _).trans ?_
    rw [Pi.add_apply,add_mul]
    refine add_le_add (hx v) ?_
    rw [← mul_sub,norm_mul,hv,one_mul,h1]
    exact hmx v

section

variable {K : Representative} {O : Set (Complement K)} {B : Raw K}

private theorem spin_prod {a : ℍ} (ha : ‖a‖ = 1) (u v : ℍ) :
    spin a (u*v) = spin a u * spin a v := by
  calc
    _ = a * u * (star a * a) * v * star a := by
      rw [(unitarity ha).1,mul_one]
      simp only [spin,mul_assoc]
    _ = _ := by simp only [spin,mul_assoc]

private theorem split (A B : Raw K) (g : Complement K → ℍ)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    δ B A g p v = D B g p v - g p * (A p v - B p v) := by
  unfold δ D
  rw [mul_sub]
  abel

private theorem descend {Γ : Type u} (F : Frame O B) (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F))
    (σ : Γ → ℍ) (T : Γ → E → E)
    (orbit : ∀ x ∈ W, ∀ y ∈ W, (Frame.π F) x = (Frame.π F) y → ∃ i, T i x = y)
    (hG : ∀ i x, x ∈ W → (Frame.G F) (T i x) = σ i * (Frame.G F) x)
    (V : E → ℍ) (hV : ∀ x ∈ W, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1)
    (hdeck : ∀ i x, star (σ i) * V (T i x) * σ i = V x) :
    ∃ g : Complement K → ℍ, (∀ p ∈ (Frame.π F) '' W, Smooth g p ∧ ‖g p‖ = 1) ∧
      ∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x)) := by
  classical
  let d := fun x => spin (star ((Frame.G F) x)) (V x)
  have hd (x) (hx : x ∈ W) (y) (hy : y ∈ W) (he : (Frame.π F) x = (Frame.π F) y) : d y = d x := by
    obtain ⟨i,rfl⟩ := orbit x hx y hy he
    have ht : spin (star (σ i)) (V (T i x)) = V x := by
      rw [spin,star_star,hdeck]
    unfold d
    rw [hG i x hx,star_mul,spin_mul,ht]
  let g := fun p => if hp : p ∈ (Frame.π F) '' W then d (Classical.choose hp) else 0
  have hg (x) (hx : x ∈ W) : g ((Frame.π F) x) = d x := by
    have h : (Frame.π F) x ∈ (Frame.π F) '' W := ⟨x,hx,rfl⟩
    have hc := Classical.choose_spec h
    unfold g
    rw [dite_eq_left h]
    exact hd x hx _ hc.1 hc.2.symm
  refine ⟨g,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hr,hl⟩ := (Frame.inv F) x (hWD hx)
    have hsx : s ((Frame.π F) x) = x := hl.eq_of_nhds
    have hw : s ((Frame.π F) x) ∈ W := by rw [hsx]; exact hx
    have he : g =ᶠ[𝓝 ((Frame.π F) x)] d ∘ s := by
      filter_upwards [hr,hs.continuousAt.eventually
        (hW.mem_nhds hw : ∀ᶠ z in 𝓝 (s ((Frame.π F) x)), z ∈ W)] with q hq hq'
      exact (congrArg g hq).symm.trans (hg _ hq')
    have hG' := ((Frame.gs F) _ (hWD hw)).contMDiffAt.comp _ hs
    have hV' := (hV _ hw).1.contMDiffAt.comp _ hs
    refine ⟨(spin_sm (star_sm hG') hV').congr_of_eventuallyEq he,?_⟩
    rw [hg _ hx]
    have hgx : ‖star ((Frame.G F) x)‖ = 1 := by
      rw [norm_star,(Frame.unit F) _ (hWD hx)]
    exact (spin_norm hgx (V x)).trans (hV _ hx).2
  · intro x hx
    rw [hg _ hx]
    exact (spin_un ((Frame.unit F) _ (hWD hx)) _).symm

private theorem preserve_error (F : Frame O B) (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F))
    (V : E → ℍ) (g : Complement K → ℍ) (hg : ∀ p ∈ (Frame.π F) '' W, Smooth g p)
    (hV : ∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x)))
    (A : Raw K) (x : E) (hx : x ∈ W) (v : E) :
    let p := (Frame.π F) x
    let w := mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
    ‖δ B A g p w‖ =
      ‖fderiv ℝ V x v - V x * spin ((Frame.G F) x) (A p w - B p w)‖ := by
  intro p w
  obtain ⟨s,hs,hr,hl⟩ := (Frame.inv F) x (hWD hx)
  have hsx : s p = x := hl.eq_of_nhds
  have hsd : s p ∈ (Frame.D F) := by rw [hsx]; exact hWD hx
  obtain ⟨hL,hu,hd⟩ := (Frame.pullback F) s p hs hsd hr
  have hg' := hg p ⟨x,hx,rfl⟩
  let H := fun q => spin (((Frame.G F) ∘ s) q) (g q)
  have hH : Smooth H p := spin_sm hL hg'
  have he : V =ᶠ[𝓝 x] H ∘ (Frame.π F) := by
    filter_upwards [hW.mem_nhds hx,hl] with z hz hz'
    change s ((Frame.π F) z) = z at hz'
    simp only [comp_apply,H,hz',hV z hz]
  have hf : fderiv ℝ V x v = spin ((Frame.G F) x) (D B g p w) := by
    have hc := mvfderiv_comp_apply x (hH.mdifferentiableAt (by simp))
      (((Frame.smooth F) _ (hWD hx)).mdifferentiableAt (by simp)) v
    rw [mvfderiv_eq_fderiv] at hc
    have hsp := spin_grad 0 B hL hg' hu w (hd w)
    change D (0 : Raw K) H p w = spin ((Frame.G F) (s p)) (D B g p w) at hsp
    rw [hsx] at hsp
    have hz : D (0 : Raw K) H p w = mvfderiv (𝓡 3) H p w := by simp [D]
    rw [hz] at hsp
    rw [he.fderiv_eq]
    exact hc.trans hsp
  rw [hf,hV _ hx,← spin_prod ((Frame.unit F) _ (hWD hx)),← spin_sub,
    spin_norm ((Frame.unit F) _ (hWD hx)),split]

end

theorem puncture_and_descent :
    (∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
      (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
    ∀ (r : E → ℝ) (A : AM), Radius r → (∀ i x, r (O i x) = r x) →
    (∀ x, ‖x‖ < 2 → 0 < r x →
      ContDiffAt ℝ 1 A x ∧ (∀ v : E, A x v ∈ su2) ∧
      ∀ i v, A (O i x) (O i v) = (τ i : Matrix2) * A x v * ((τ i)⁻¹ : SU2).val) →
    (∃ R : ℝ, ∀ x ∈ U, 0 < r x → ‖A x‖ ≤ R) →
    ∀ (q : E → ℝ), MemLp q 2 μ → (∀ᵐ x ∂μ, size A x ≤ q x) →
    ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 μ ≤ η →
    ∃ (V : E → ℍ) (M : E → ℝ),
      (∀ x ∈ Metric.closedBall (0 : E) 1, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
      (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ C * η ∧
      ∀ᵐ x ∂μ, ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (A x v)‖ ≤ M x * ‖v‖) ∧
    ∀ (K : Representative) (O : Set (Complement K)) (B : Raw K) (Γ : Type u)
      (F : Frame O B) (W : Set E), IsOpen W → W ⊆ (Frame.D F) →
    ∀ (σ : Γ → ℍ) (T : Γ → E → E),
      (∀ x ∈ W, ∀ y ∈ W, (Frame.π F) x = (Frame.π F) y → ∃ i, T i x = y) →
      (∀ i x, x ∈ W → (Frame.G F) (T i x) = σ i * (Frame.G F) x) →
    ∀ V : E → ℍ, (∀ x ∈ W, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) →
      (∀ i x, star (σ i) * V (T i x) * σ i = V x) →
    ∃ g : Complement K → ℍ, (∀ p ∈ (Frame.π F) '' W, Smooth g p ∧ ‖g p‖ = 1) ∧
      (∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x))) ∧
      ∀ (A' : Raw K) (x : E), x ∈ W → ∀ v : E,
        let p := (Frame.π F) x
        let w := mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
        ‖δ B A' g p w‖ =
          ‖fderiv ℝ V x v - V x * spin ((Frame.G F) x) (A' p w - B p w)‖ := by
  constructor
  · obtain ⟨ρ,ψ,h,ε,C,hε,hC,hsel⟩ := smooth_gauge_on_the_puncture.{u}
    refine ⟨ρ,ψ,h,ε,C,hε,hC,?_⟩
    intro Γ _ _ O τ hO hτ r A hr hi hs hb q hq ha η hη he hn
    exact hsel Γ O τ hO hτ r A hr ⟨hi,hs,hb⟩ q hq ha η hη he hn
  · intro K O B Γ F W hW hWD σ T horbit hG V hV hdeck
    obtain ⟨g,hg,hv⟩ := descend F W hW hWD σ T horbit hG V hV hdeck
    refine ⟨g,hg,hv,?_⟩
    intro A' x hx v
    exact preserve_error F W hW hWD V g (fun p hp => (hg p hp).1) hv A' x hx v

private theorem checkedExpected :
  (∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
      (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
    ∀ (r : E → ℝ) (A : AM), Radius r → (∀ i x, r (O i x) = r x) →
    (∀ x, ‖x‖ < 2 → 0 < r x →
      ContDiffAt ℝ 1 A x ∧ (∀ v : E, A x v ∈ su2) ∧
      ∀ i v, A (O i x) (O i v) = (τ i : Matrix2) * A x v * ((τ i)⁻¹ : SU2).val) →
    (∃ R : ℝ, ∀ x ∈ U, 0 < r x → ‖A x‖ ≤ R) →
    ∀ (q : E → ℝ), MemLp q 2 μ → (∀ᵐ x ∂μ, size A x ≤ q x) →
    ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 μ ≤ η →
    ∃ (V : E → ℍ) (M : E → ℝ),
      (∀ x ∈ Metric.closedBall (0 : E) 1, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
      (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ C * η ∧
      ∀ᵐ x ∂μ, ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (A x v)‖ ≤ M x * ‖v‖) ∧
    ∀ (K : Representative) (O : Set (Complement K)) (B : Raw K) (Γ : Type u)
      (F : Frame O B) (W : Set E), IsOpen W → W ⊆ (Frame.D F) →
    ∀ (σ : Γ → ℍ) (T : Γ → E → E),
      (∀ x ∈ W, ∀ y ∈ W, (Frame.π F) x = (Frame.π F) y → ∃ i, T i x = y) →
      (∀ i x, x ∈ W → (Frame.G F) (T i x) = σ i * (Frame.G F) x) →
    ∀ V : E → ℍ, (∀ x ∈ W, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) →
      (∀ i x, star (σ i) * V (T i x) * σ i = V x) →
    ∃ g : Complement K → ℍ, (∀ p ∈ (Frame.π F) '' W, Smooth g p ∧ ‖g p‖ = 1) ∧
      (∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x))) ∧
      ∀ (A' : Raw K) (x : E), x ∈ W → ∀ v : E,
        let p := (Frame.π F) x
        let w := mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π F) x v
        ‖δ B A' g p w‖ =
          ‖fderiv ℝ V x v - V x * spin ((Frame.G F) x) (A' p w - B p w)‖ := puncture_and_descent.{u}

end KnotHolonomy.ProofExecution20261113.OriginalADeckInvariantGaugeDescendsWithTheSameError
