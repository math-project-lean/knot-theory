import KnotHolonomy.ProofExecution20261113.OriginalTheSameThreeBallJetSuppliesASmoothQuaternionApproximation
import KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
import KnotHolonomy.ProofExecution20261113.TheEquivariantPhysicalSmallCurvatureCoulombGaugeOnTheUnitBallWithTheFullMatrixAndWeakEquations
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus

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

open Set Filter MeasureTheory
open scoped Topology ContDiff Quaternion ENNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113.TheEquivariantPhysicalSmallCurvatureCoulombGaugeOnTheUnitBallWithTheFullMatrixAndWeakEquations
open NormedSpace
open scoped RealInnerProductSpace Classical
open private preserves_ball_measure from
  KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
open KnotHolonomy.ProofExecution20261113.OriginalTheSameThreeBallJetSuppliesASmoothQuaternionApproximation
open private E e K μ X G val dval field pack_eq field_eq sum_control vol6 from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameThreeBallJetSuppliesASmoothQuaternionApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge

universe u

private theorem reComm (x y : ℍ) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem skewR (x a : ℍ) (ha : a.re = 0) : ⟪x, x * a⟫ = 0 := by
  change (x * star (x * a)).re = 0
  rw [star_mul,← mul_assoc,reComm,← mul_assoc,Quaternion.star_mul_self,
    Quaternion.coe_mul_eq_smul,Quaternion.re_smul,Quaternion.re_star,ha,smul_zero]

private theorem skewL (x b : ℍ) (hb : b.re = 0) : ⟪x, b * x⟫ = 0 := by
  change (x * star (b * x)).re = 0
  rw [star_mul,← mul_assoc,Quaternion.self_mul_star,Quaternion.coe_mul_eq_smul,
    Quaternion.re_smul,Quaternion.re_star,hb,smul_zero]

private theorem direction (r dr : ℝ) (hr : 0 ≤ r) (u du a b : ℍ)
    (hu : ⟪u,du⟫ = 0) (ha : a.re = 0) (hb : b.re = 0) :
    r * ‖du + b*u - u*a‖ ≤
      ‖(r • du + dr • u) + b*(r • u) - (r • u)*a‖ := by
  let v := du + b*u - u*a
  have h : ⟪u,v⟫ = 0 := by
    dsimp only [v]
    rw [inner_sub_right,inner_add_right,hu,skewL _ _ hb,skewR _ _ ha]
    simp
  have h₁ : ⟪dr • u,r • v⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_smul_right,h]
    simp
  have he : (r • du + dr • u) + b*(r • u) - (r • u)*a = dr • u + r • v := by
    dsimp only [v]
    rw [mul_smul_comm,smul_mul_assoc,smul_sub,smul_add,add_comm (r • du)]
    abel
  rw [he]
  change r * ‖v‖ ≤ _
  have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_real h₁
  have hm : r * ‖v‖ = ‖r • v‖ := by rw [norm_smul,Real.norm_of_nonneg hr]
  rw [hm]
  nlinarith [sq_nonneg ‖dr • u‖,norm_nonneg (r • v),norm_nonneg (dr • u + r • v)]

private theorem polar_smooth.{v₁} {E : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℍ) (x : E) (hF : ContDiffAt ℝ ∞ F x) (hx : F x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => NormedSpace.normalize (F y)) x :=
  ((hF.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hF

private theorem residual.{v₁} {E : Type v₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℍ) (x : E) (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (v : E) (a b : ℍ) (ha : a.re = 0) (hb : b.re = 0) :
    let U := fun y => NormedSpace.normalize (F y)
    ‖F x‖ * ‖fderiv ℝ U x v + b * U x - U x * a‖ ≤
      ‖fderiv ℝ F x v + b * F x - F x * a‖ := by
  intro U
  let r := fun y => ‖F y‖
  have hr : DifferentiableAt ℝ r x := hF.norm ℝ hx
  have hu : DifferentiableAt ℝ U x := (hr.inv (norm_ne_zero_iff.mpr hx)).smul hF
  have he : ∀ y, r y • U y = F y := fun _ => norm_smul_normalize _
  have hv : ∀ᶠ y in 𝓝 x, ‖U y‖ ^ 2 = 1 := by
    filter_upwards [hF.continuousAt.eventually_ne hx] with y hy
    rw [show ‖U y‖ = 1 from norm_normalize hy, one_pow]
  have hz : (2 • (innerSL ℝ (U x)).comp (fderiv ℝ U x) : E →L[ℝ] ℝ) = 0 :=
    hu.hasFDerivAt.norm_sq.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hv)
  have ho : ⟪U x, fderiv ℝ U x v⟫ = 0 := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) hz
    rw [two_smul] at h
    change ⟪U x, fderiv ℝ U x v⟫ + ⟪U x, fderiv ℝ U x v⟫ = 0 at h
    linarith only [h]
  have hd : r x • fderiv ℝ U x v + fderiv ℝ r x v • U x = fderiv ℝ F x v := by
    have h := fderiv_fun_smul hr hu
    rw [show (fun y => r y • U y) = F from funext he] at h
    exact congrArg (fun L : E →L[ℝ] ℍ => L v) h.symm
  have hp := direction (r x) (fderiv ℝ r x v) (norm_nonneg _) (U x) (fderiv ℝ U x v)
    a b ho ha hb
  rw [hd,he] at hp
  exact hp

section

variable {Γ : Type u} [Group Γ] [Fintype Γ]

private structure Pullback (Γ : Type u) [Group Γ] where
  O : Γ → E ≃ₗᵢ[ℝ] E
  T : Γ → ℍ →L[ℝ] ℍ
  hO : ∀ i j p, O (i*j) p = O i (O j p)
  hT : ∀ i j v, T (i*j) v = T j (T i v)
  hmul : ∀ i a b, T i (a*b) = T i a * T i b
  hnorm : ∀ i v, ‖T i v‖ = ‖v‖

private def symmSum (D : Pullback Γ) (g : E → ℍ) (p : E) :=
  ∑ i, D.T i (g (D.O i p))

private theorem symmSum_smooth (D : Pullback Γ) (g : E → ℍ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (symmSum D g) :=
  ContDiff.sum (f := fun i p => D.T i (g (D.O i p))) fun i _ =>
    (D.T i).contDiff.comp (hg.comp (D.O i).toContinuousLinearEquiv.contDiff)

private theorem symmSum_fixed (D : Pullback Γ) (g : E → ℍ) (j : Γ) (p : E) :
    D.T j (symmSum D g (D.O j p)) = symmSum D g p := by
  unfold symmSum
  rw [map_sum]
  calc
    _ = ∑ i, D.T (i*j) (g (D.O (i*j) p)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [D.hO,D.hT]
    _ = _ := Equiv.sum_comp (Equiv.mulRight j) (fun i => D.T i (g (D.O i p)))

omit [Fintype Γ] in
private theorem stays (D : Pullback Γ) (i : Γ) (p : E) (hp : p ∈ K) : D.O i p ∈ K := by
  simpa [K,Metric.mem_closedBall,dist_zero_right] using hp

private theorem symmSum_lower (D : Pullback Γ) (g : E → ℍ) (x : G)
    (hu : ∀ p : ↥K, ‖val x p‖ = 1)
    (heq : ∀ i, ∀ p q : ↥K, q.val = D.O i p.val → val x p = D.T i (val x q))
    (η : ℝ) (hh : η ≤ 1/2) (hv : ∀ p : ↥K, ‖g p.val - val x p‖ ≤ η)
    (p : E) (hp : p ∈ K) :
    (Fintype.card Γ : ℝ) / 2 ≤ ‖symmSum D g p‖ := by
  let y : ↥K := ⟨p,hp⟩
  have hi (i : Γ) : ‖D.T i (g (D.O i p)) - val x y‖ ≤ 1/2 := by
    let z : ↥K := ⟨D.O i p,stays D i p hp⟩
    rw [heq i y z rfl, ← map_sub,D.hnorm]
    exact (hv z).trans hh
  have ht : ‖symmSum D g p - (Fintype.card Γ : ℝ) • val x y‖ ≤
      (Fintype.card Γ : ℝ) / 2 := by
    have hm : ∑ _ : Γ, val x y = (Fintype.card Γ : ℝ) • val x y := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [symmSum,←hm,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_)
    simp
    linarith
  have ht' := (abs_norm_sub_norm_le _ _).trans ht
  rw [norm_smul,hu,mul_one,Real.norm_of_nonneg (by positivity)] at ht'
  linarith [(abs_le.mp ht').1]

private theorem symmSum_bound (D : Pullback Γ) (g : E → ℍ) (hg : ContDiff ℝ ∞ g)
    (A : E → E → ℍ) (hA : ∀ i p v, D.T i (A (D.O i p) (D.O i v)) = A p v)
    (m : E → ℝ)
    (hd : ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - g p * A p v‖ ≤ m p * ‖v‖) :
    ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ (symmSum D g) p v - symmSum D g p * A p v‖ ≤
      (∑ i, m (D.O i p)) * ‖v‖ := by
  have ht : ∀ i, ∀ᵐ p ∂μ, ∀ v : E,
      ‖fderiv ℝ g (D.O i p) v - g (D.O i p) * A (D.O i p) v‖ ≤ m (D.O i p) * ‖v‖ :=
    fun i => (preserves_ball_measure (D.O i)).quasiMeasurePreserving.ae hd
  filter_upwards [Filter.eventually_all.mpr ht] with p hp
  intro v
  let L := fun i => (D.O i).toContinuousLinearEquiv.toContinuousLinearMap
  let a := fun i => (D.T i).comp ((fderiv ℝ g (D.O i p)).comp (L i))
  have hf : HasFDerivAt (symmSum D g) (∑ i, a i) p :=
    HasFDerivAt.fun_sum (A := fun i p => D.T i (g (D.O i p))) fun i _ =>
      (D.T i).hasFDerivAt.comp p (((hg.differentiable (by simp)) (D.O i p)).hasFDerivAt.comp
        p (L i).hasFDerivAt)
  rw [hf.fderiv,_root_.sum_apply,symmSum,Finset.sum_mul,← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  change ‖D.T i (fderiv ℝ g (D.O i p) (D.O i v)) - D.T i (g (D.O i p)) * A p v‖ ≤ _
  have eq := hA i p v
  rw [← eq, ← D.hmul,← map_sub,D.hnorm]
  simpa using hp i (D.O i v)

private theorem normalized_ball (D : Pullback Γ) (g : E → ℍ) (hg : ContDiff ℝ ∞ g)
    (A : E → E → ℍ) (hA : ∀ i p v, D.T i (A (D.O i p) (D.O i v)) = A p v)
    (ha : ∀ p v, (A p v).re = 0)
    (m : E → ℝ) (hm : MemLp m 6 μ)
    (hd : ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - g p * A p v‖ ≤ m p * ‖v‖)
    (hb : ∀ p ∈ K, (Fintype.card Γ : ℝ) / 2 ≤ ‖symmSum D g p‖) :
    ∃ (U : E → ℍ) (M : E → ℝ),
      (∀ p ∈ K, ContDiffAt ℝ ∞ U p ∧ ‖U p‖ = 1) ∧
      (∀ i p, D.T i (U (D.O i p)) = U p) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ 2 * lpNorm m 6 μ ∧
      ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ U p v - U p * A p v‖ ≤ M p * ‖v‖ := by
  let F := symmSum D g
  let U := fun p => NormedSpace.normalize (F p)
  let n := (Fintype.card Γ : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hnz : ∀ p ∈ K, F p ≠ 0 :=
    fun p hp => norm_pos_iff.mp ((half_pos hn).trans_le (hb p hp))
  let m' := fun p => ∑ i, m (D.O i p)
  obtain ⟨hm',hb'⟩ := sum_control (fun i => m ∘ D.O i)
    (fun i => hm.comp_measurePreserving (preserves_ball_measure (D.O i)))
    (lpNorm m 6 μ) (fun i => by
      rw [← toReal_eLpNorm,← toReal_eLpNorm,
        eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (preserves_ball_measure (D.O i))])
  have hF : ContDiff ℝ ∞ F := symmSum_smooth D g hg
  refine ⟨U,(2/n) • m',?_,?_,hm'.const_smul _,?_,?_⟩
  · intro p hp
    exact ⟨polar_smooth F p (hF.contDiffAt) (hnz p hp),norm_normalize (hnz p hp)⟩
  · intro i p
    have he : D.T i (F (D.O i p)) = F p := symmSum_fixed D g i p
    have hnorm := congrArg (fun q : ℍ => ‖q‖) he
    rw [D.hnorm] at hnorm
    simp only [U,NormedSpace.normalize,map_smul,he,hnorm]
  · rw [lpNorm_const_smul]
    change ‖(2/n : ℝ)‖ * lpNorm m' 6 μ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2/n)).trans_eq (by
      change 2/n * (n * lpNorm m 6 μ) = _
      field_simp)
  · filter_upwards [symmSum_bound D g hg A hA m hd,ae_restrict_mem (μ := (volume : Measure E))
      (s := Metric.ball (0 : E) 1) Metric.isOpen_ball.measurableSet] with p hp hpk
    intro v
    have hkp := Metric.ball_subset_closedBall hpk
    have h := residual F p ((hF.differentiable (by simp)) p) (hnz p hkp)
      v (A p v) 0 (ha p v) rfl
    dsimp only at h
    simp only [zero_mul,add_zero] at h
    have hle : n/2 * ‖fderiv ℝ U p v - U p * A p v‖ ≤ m' p * ‖v‖ :=
      (mul_le_mul_of_nonneg_right (hb p hkp) (norm_nonneg _)).trans (h.trans (hp v))
    change _ ≤ 2/n * m' p * ‖v‖
    rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ hn]
    linarith

end

private theorem unit_of_square (q : ℍ) (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

private theorem deck {Γ : Type u} [Group Γ] (O : Γ → E ≃ₗᵢ[ℝ] E)
    (hO : ∀ i j p, O (i*j) p = O i (O j p))
    (σ : Γ → ℍ) (hσ : ∀ i j, σ (i*j) = σ i * σ j)
    (h1 : ∀ i, Quaternion.normSq (σ i) = 1) :
    ∃ D : Pullback Γ, D.O = O ∧ ∀ i q, D.T i q = star (σ i) * q * σ i := by
  let T := fun i =>
    ((ContinuousLinearMap.mul ℝ ℍ).flip (σ i)).comp
      (ContinuousLinearMap.mul ℝ ℍ (star (σ i)))
  have ht : ∀ i q, T i q = star (σ i) * q * σ i := fun _ _ => rfl
  have ho (i j : Γ) (v : ℍ) : T (i*j) v = T j (T i v) := by
    simp only [ht,hσ,star_mul,mul_assoc]
  have hm (i : Γ) (a b : ℍ) : T i (a*b) = T i a * T i b := by
    have hu : σ i * star (σ i) = 1 := by rw [Quaternion.self_mul_star,h1]; simp
    rw [ht,ht,ht]
    simp only [mul_assoc]
    rw [← mul_assoc (σ i) (star (σ i)),hu,one_mul]
  have hn (i : Γ) (v : ℍ) : ‖T i v‖ = ‖v‖ := by
    simp [ht,norm_mul,unit_of_square _ (h1 i)]
  exact ⟨⟨O,T,hO,ho,hm,hn⟩,rfl,ht⟩

private def get (u : X) (p : E) := if h : p ∈ K then u ⟨p,h⟩ else 0
private def extVal (x : G) (p : E) : ℍ :=
  ⟨get (x 0).1 p,get (x 1).1 p,get (x 2).1 p,get (x 3).1 p⟩
private theorem extRead (x : G) (p : ↥K) : extVal x p.val = val x p := by
  rw [val,pack_eq]
  simp [extVal,get,p.property]

private theorem bound (A₀ : E → E →L[ℝ] Matrix2) (h : ContDiff ℝ 1 A₀) (ψ : Matrix2 →L[ℝ] ℍ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p : ↥K, ∀ v : E, ‖ψ (A₀ p.val v)‖ ≤ c * ‖v‖ := by
  have hc : Continuous (fun p => ψ.comp (A₀ p)) :=
    continuous_const.clm_comp h.continuous
  obtain ⟨c,hc'⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (f := fun p : E => ψ.comp (A₀ p)) hc.continuousOn
  refine ⟨c,(norm_nonneg _).trans (hc' 0 (Metric.mem_closedBall_self zero_le_one)),?_⟩
  exact fun p v => (ψ.comp (A₀ p.val)).le_of_opNorm_le (hc' _ p.property) v

theorem smooth_local_gauge :
    ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), (
      (∀ q : ℍ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A = ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩) ∧
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧ (∀ q r, ρ (q*r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val))
    ) ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (Γ : Type u) [Group Γ] [Fintype Γ]
      (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
    (∀ i j p, O (i*j) p = O i (O j p)) → (∀ i j, τ (i*j) = τ i * τ j) →
    ∀ A₀ : E → E →L[ℝ] Matrix2, ContDiff ℝ 1 A₀ → (∀ p v, A₀ p v ∈ su2) →
    (∀ i p v, A₀ (O i p) (O i v) =
      (τ i : Matrix2) * A₀ p v * ((τ i)⁻¹ : SU2).val) →
    ∀ η : ℝ, 0 < η → η ≤ ε → (∫ p in Metric.ball (0 : E) 1,
      ‖fun i j : Fin 3 => matrixFormCurvature A₀ p (e i) (e j)‖ ^ 2) ≤ η ^ 2 →
    ∃ (U : E → ℍ) (M : E → ℝ),
      (∀ p ∈ K, ContDiffAt ℝ ∞ U p ∧ ‖U p‖ = 1) ∧
      (∀ i p, star (ψ (τ i).val) * U (O i p) * ψ (τ i).val = U p) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ C * η ∧
      ∀ᵐ p ∂μ, ∀ v : E,
        ‖fderiv ℝ U p v - U p * ψ (A₀ p v)‖ ≤ M p * ‖v‖ := by
  obtain ⟨ρ,ψ,hE,hψ,h₁,hL,hm,hs,hD,hU,hP,hLie,hGrp,
    η₀,C₀,hη₀,hC₀,hsel⟩ :=
    one_small_physical_curvature_threshold_supplies_a_true_finite_equivariant_su2_coulomb_gauge_and_the_full_first_jet_bound.{u}
  have hinj : Function.Injective ρ := Function.LeftInverse.injective hL
  obtain ⟨J,_,major⟩ := the_same_three_ball_jet_supplies_a_smooth_quaternion_approximation
  let c := vol6 + 4 * ‖J‖ + 3 * ‖J‖ * C₀
  have hv : 0 ≤ vol6 := by unfold vol6; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨ρ,ψ,⟨hE,hψ,h₁,hL,hm,hs,hD,hU,hP,hLie,hGrp⟩,
    min η₀ (1/2),2*c+1,lt_min hη₀ (by norm_num),by linarith,?_⟩
  intro Γ _ _ O τ hO hτ A₀ hA₀ hA hCov η hη hsmall henergy
  obtain ⟨hη',hhalf⟩ := le_min_iff.mp hsmall
  obtain ⟨x,⟨⟨hx,hx₁⟩,hxT⟩,w,⟨hw,_⟩,hwb,_,_,_,_,_,_,_,hfit,_⟩ :=
    hsel Γ O τ A₀ hA₀ hA hCov η hη.le hη' henergy
  let σ := fun i => ψ (τ i).val
  have hG (i : Γ) : ρ (σ i) = (τ i).val := (hGrp _).1
  have hσ (i j : Γ) : σ (i*j) = σ i * σ j := by
    apply hinj
    rw [hm,hG,hG,hG,hτ]
    rfl
  have hσ₁ : ∀ i, Quaternion.normSq (σ i) = 1 := fun i => (hGrp _).2.1
  obtain ⟨D,hDO,hDT⟩ := deck O hO σ hσ hσ₁
  have hxU (p : ↥K) : ‖val x p‖ = 1 := by
    rw [← extRead]
    exact unit_of_square _ (hx₁ p)
  have hxD (i : Γ) (p q : ↥K) (h : q.val = D.O i p.val) :
      val x p = D.T i (val x q) := by
    rw [hDO] at h
    rw [hDT,← extRead,← extRead]
    exact hxT i p q h
  let A : E → E → ℍ := fun p v => ψ (A₀ p v)
  have ha (p v : E) : (A p v).re = 0 := (hLie _ (hA p v)).2
  have hAR (p v : E) : ρ (A p v) = A₀ p v := (hLie _ (hA p v)).1
  have hvA (i : Γ) (p v : E) : D.T i (A (D.O i p) (D.O i v)) = A p v := by
    have hq : A (O i p) (O i v) = σ i * A p v * star (σ i) := by
      apply hinj
      rw [hAR,hCov,hm,hm,hAR,hG,
        show star (σ i) = ψ ((τ i)⁻¹ : SU2).val from (hGrp _).2.2.symm,
        (hGrp ((τ i)⁻¹ : SU2)).1]
    have hs₁ : star (σ i) * σ i = 1 := by rw [Quaternion.star_mul_self,hσ₁]; simp
    rw [hDO,hDT,hq]
    simp only [mul_assoc,hs₁,mul_one]
    rw [← mul_assoc,hs₁,one_mul]
  have hfit' : ∀ᵐ p ∂μ, ∀ hp : p ∈ K, ∀ v : E,
      dval x p v = val x ⟨p,hp⟩ * A p v - field w p v * val x ⟨p,hp⟩ := by
    filter_upwards [hfit] with p he
    intro hp v
    apply hinj
    rw [map_sub,hm,hm,hAR,dval,pack_eq,field_eq,← extRead]
    exact he v
  obtain ⟨C,hC,hCA⟩ := bound A₀ hA₀ ψ
  obtain ⟨g,m,hg,hv',hm',hb',hd⟩ :=
    major A C hC hCA x hx hxU w hw hfit' η hη C₀ hwb
  obtain ⟨U,M,hU',hUT,hM,hb,hf⟩ :=
    normalized_ball D g hg A hvA ha m hm' hd (symmSum_lower D g x hxU hxD η hhalf hv')
  refine ⟨U,M,hU',?_,hM,?_,hf⟩
  · intro i p
    have h := hUT i p
    rw [hDT,hDO] at h
    exact h
  · change lpNorm m 6 μ ≤ c * η at hb'
    linarith

private theorem checkedExpected :
  ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), (
      (∀ q : ℍ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A = ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩) ∧
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧ (∀ q r, ρ (q*r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val))
    ) ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (Γ : Type u) [Group Γ] [Fintype Γ]
      (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
    (∀ i j p, O (i*j) p = O i (O j p)) → (∀ i j, τ (i*j) = τ i * τ j) →
    ∀ A₀ : E → E →L[ℝ] Matrix2, ContDiff ℝ 1 A₀ → (∀ p v, A₀ p v ∈ su2) →
    (∀ i p v, A₀ (O i p) (O i v) =
      (τ i : Matrix2) * A₀ p v * ((τ i)⁻¹ : SU2).val) →
    ∀ η : ℝ, 0 < η → η ≤ ε → (∫ p in Metric.ball (0 : E) 1,
      ‖fun i j : Fin 3 => matrixFormCurvature A₀ p (e i) (e j)‖ ^ 2) ≤ η ^ 2 →
    ∃ (U : E → ℍ) (M : E → ℝ),
      (∀ p ∈ K, ContDiffAt ℝ ∞ U p ∧ ‖U p‖ = 1) ∧
      (∀ i p, star (ψ (τ i).val) * U (O i p) * ψ (τ i).val = U p) ∧
      MemLp M 6 μ ∧ lpNorm M 6 μ ≤ C * η ∧
      ∀ᵐ p ∂μ, ∀ v : E,
        ‖fderiv ℝ U p v - U p * ψ (A₀ p v)‖ ≤ M p * ‖v‖ := smooth_local_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge
