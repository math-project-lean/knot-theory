import KnotHolonomy.Unknotting.DiagramEquivalence.NormedTimeDependentFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# Actual motion of finitely many distinct circle points

A moving squared-distance interpolation basis extends the actual angular node
velocities. A compact radial cutoff yields a smooth compactly supported plane
field tangent to every centered circle. Its actual ODE flow restricts to a
circle diffeotopy and follows all prescribed node trajectories by uniqueness.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CirclePointMotion

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

variable {n : ℕ}

/-- The complex coordinate of an actual moving circle point. -/
def node (p : ℝ → Fin n → Circle) (i : Fin n) (t : ℝ) : ℂ := p t i

theorem node_contDiff {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i)) (i : Fin n) :
    ContDiff ℝ ∞ (node p i) :=
  ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (hs i)).contDiff

theorem normSq_contDiff : ContDiff ℝ ∞ Complex.normSq := by
  change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- The real squared-distance cardinal basis, with moving distinct nodes. -/
def basis (p : ℝ → Fin n → Circle) (i : Fin n) (t : ℝ) (z : ℂ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    Complex.normSq (z - node p j t) / Complex.normSq (node p i t - node p j t)

theorem node_sub_ne_zero {p : ℝ → Fin n → Circle}
    (hi : ∀ t, Injective (p t)) (t : ℝ) {i j : Fin n} (hij : i ≠ j) :
    node p i t - node p j t ≠ 0 := by
  intro h
  exact hij (hi t (Circle.ext (sub_eq_zero.mp h)))

@[simp] theorem basis_self {p : ℝ → Fin n → Circle}
    (hi : ∀ t, Injective (p t)) (i : Fin n) (t : ℝ) :
    basis p i t (node p i t) = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  exact div_self ((Complex.normSq_pos.mpr (node_sub_ne_zero hi t (Finset.mem_erase.mp hj).1.symm)).ne')

@[simp] theorem basis_other (p : ℝ → Fin n → Circle) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    basis p i t (node p j t) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  simp

theorem basis_contDiff {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t, Injective (p t)) (i : Fin n) :
    ContDiff ℝ ∞ (fun q : ℝ × ℂ => basis p i q.1 q.2) := by
  apply contDiff_prod
  intro j hj
  apply (normSq_contDiff.comp (contDiff_snd.sub ((node_contDiff hs j).comp contDiff_fst))).div
    (normSq_contDiff.comp (((node_contDiff hs i).comp contDiff_fst).sub
      ((node_contDiff hs j).comp contDiff_fst)))
  intro q
  exact (Complex.normSq_pos.mpr (node_sub_ne_zero hi q.1 (Finset.mem_erase.mp hj).1.symm)).ne'

/-- Angular speed computed from the actual complex derivative. -/
def angularSpeed (p : ℝ → Fin n → Circle) (i : Fin n) (t : ℝ) : ℝ :=
  ((starRingEnd ℂ) (node p i t) * deriv (node p i) t).im

theorem angularSpeed_contDiff {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i)) (i : Fin n) :
    ContDiff ℝ ∞ (angularSpeed p i) := by
  exact Complex.imCLM.contDiff.comp
    ((Complex.conjCLE.contDiff.comp (node_contDiff hs i)).mul
      (contDiff_infty_iff_deriv.mp (node_contDiff hs i)).2)

/-- Differentiate the real squared norm using the actual real and imaginary derivatives. -/
theorem hasDerivAt_normSq {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * ((f t).re * v.re + (f t).im * v.im)) t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  convert (hr.mul hr).add (hi.mul hi) using 1
  · funext s
    simp [Complex.normSq_apply]
  · simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

/-- Unit norm forces the actual node velocity into the circle tangent line. -/
theorem node_hasDerivAt {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i)) (i : Fin n) (t : ℝ) :
    HasDerivAt (node p i) (angularSpeed p i t • (Complex.I * node p i t)) t := by
  have hd := ((node_contDiff hs i).differentiable (by simp) t).hasDerivAt
  have hn := hasDerivAt_normSq hd
  have hconst : HasDerivAt (fun s => Complex.normSq (node p i s)) 0 t := by
    simpa only [node, Circle.normSq_coe] using (hasDerivAt_const t (1 : ℝ))
  have hv : ((starRingEnd ℂ) (node p i t) * deriv (node p i) t).re = 0 := by
    have he := hn.unique hconst
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith
  have heq : (starRingEnd ℂ) (node p i t) * deriv (node p i) t =
      Complex.I * (angularSpeed p i t : ℂ) := by
    apply Complex.ext
    · simpa using hv
    · simp [angularSpeed]
  have hvelocity : deriv (node p i) t = angularSpeed p i t • (Complex.I * node p i t) := by
    calc
      deriv (node p i) t = node p i t * ((starRingEnd ℂ) (node p i t) * deriv (node p i) t) := by
        rw [← mul_assoc, Complex.mul_conj]
        simp [node]
      _ = node p i t * (Complex.I * (angularSpeed p i t : ℂ)) := congrArg _ heq
      _ = angularSpeed p i t • (Complex.I * node p i t) := by
        simp only [Complex.real_smul]
        ring
  rwa [hvelocity] at hd

/-- The interpolated real angular velocity on the plane. -/
def angularField (p : ℝ → Fin n → Circle) (q : ℝ × ℂ) : ℝ :=
  ∑ i, angularSpeed p i q.1 * basis p i q.1 q.2

theorem angularField_contDiff {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t, Injective (p t)) : ContDiff ℝ ∞ (angularField p) := by
  apply ContDiff.sum
  intro i _
  exact ((angularSpeed_contDiff hs i).comp contDiff_fst).mul (basis_contDiff hs hi i)

@[simp] theorem angularField_node {p : ℝ → Fin n → Circle}
    (hi : ∀ t, Injective (p t)) (i : Fin n) (t : ℝ) :
    angularField p (t, node p i t) = angularSpeed p i t := by
  unfold angularField
  rw [Finset.sum_eq_single i]
  · simp [basis_self hi]
  · intro j _ hji
    rw [basis_other p hji, mul_zero]
  · simp

/-- A smooth circle node has zero derivative outside the stationary time window. -/
theorem node_deriv_eq_zero_outside {p : ℝ → Fin n → Circle}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    (i : Fin n) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : deriv (node p i) t = 0 := by
  rcases not_and_or.mp ht with hneg | hpos
  · have ht0 : t < 0 := lt_of_not_ge hneg
    have heq : node p i =ᶠ[𝓝 t] (fun _ => node p i 0) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      change (p s i : ℂ) = (p 0 i : ℂ)
      rw [hleft s hs.le]
    exact ((hasDerivAt_const t (node p i 0)).congr_of_eventuallyEq heq).deriv
  · have ht1 : 1 < t := lt_of_not_ge hpos
    have heq : node p i =ᶠ[𝓝 t] (fun _ => node p i 1) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      change (p s i : ℂ) = (p 1 i : ℂ)
      rw [hright s hs.le]
    exact ((hasDerivAt_const t (node p i 1)).congr_of_eventuallyEq heq).deriv

/-- The scalar interpolation vanishes at every spatial point outside the time window. -/
theorem angularField_eq_zero_outside {p : ℝ → Fin n → Circle}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (z : ℂ) : angularField p (t,z) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [angularSpeed, node_deriv_eq_zero_outside hleft hright i ht]

/-- A fixed smooth spatial cutoff equal to one on the whole unit circle. -/
def radialBump : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩

@[simp] theorem radialBump_circle (z : Circle) : radialBump (z : ℂ) = 1 := by
  apply radialBump.one_of_mem_closedBall
  simp [Metric.mem_closedBall, radialBump]

/-- The actual compactly supported plane field, tangent to centered circles. -/
def field (p : ℝ → Fin n → Circle) (q : ℝ × ℂ) : ℂ :=
  (radialBump q.2 * angularField p q) • (Complex.I * q.2)

theorem field_contDiff {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t, Injective (p t)) : ContDiff ℝ ∞ (field p) :=
  ((radialBump.contDiff.comp contDiff_snd).mul (angularField_contDiff hs hi)).smul
    (contDiff_const.mul contDiff_snd)

theorem field_hasCompactSupport {p : ℝ → Fin n → Circle}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    HasCompactSupport (field p) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod radialBump.hasCompactSupport)
  intro q hq
  change field p q ≠ 0 at hq
  constructor
  · by_contra ht
    apply hq
    simp [field, angularField_eq_zero_outside hleft hright ht]
  · by_contra hz
    apply hq
    simp [field, image_eq_zero_of_notMem_tsupport hz]

/-- Every prescribed node follows this actual field for all real time. -/
theorem node_solves_field {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t, Injective (p t)) (i : Fin n) (t : ℝ) :
    HasDerivAt (node p i) (field p (t, node p i t)) t := by
  rw [field, angularField_node hi]
  have hb : radialBump (node p i t) = 1 := radialBump_circle (p t i)
  rw [hb, one_mul]
  exact node_hasDerivAt hs i t

/-- An actual compact plane field tangent to circles preserves squared norm along its flow. -/
theorem normSq_flow_of_tangent
    (Z : ℝ × ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (hc : HasCompactSupport Z)
    (htan : ∀ q : ℝ × ℂ, ∃ a : ℝ, Z q = a • (Complex.I * q.2)) (t : ℝ) (z : ℂ) :
    Complex.normSq (normedTimeDependentFlow Z hZ hc t z) = Complex.normSq z := by
  let γ : ℝ → ℂ := fun s => normedTimeDependentFlow Z hZ hc s z
  have hd : ∀ s, HasDerivAt (fun r => Complex.normSq (γ r)) 0 s := by
    intro s
    have h := hasDerivAt_normSq (normedTimeDependentFlow_hasDerivAt Z hZ hc z s)
    obtain ⟨a, ha⟩ := htan (s, γ s)
    change HasDerivAt (fun r => Complex.normSq (γ r))
      (2 * ((γ s).re * (Z (s, γ s)).re + (γ s).im * (Z (s, γ s)).im)) s at h
    rw [ha] at h
    convert h using 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [γ] using he

/-- Norm preservation also holds for the canonical inverse diffeotopy. -/
theorem norm_preserving_symm
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ) ∞ ℂ)
    (hn : ∀ (t : unitInterval) (z : ℂ), ‖Φ (t,z)‖ = ‖z‖)
    (t : unitInterval) (z : ℂ) : ‖Φ.symm (t,z)‖ = ‖z‖ := by
  calc
    ‖Φ.symm (t,z)‖ = ‖Φ (t, Φ.symm (t,z))‖ := (hn t _).symm
    _ = ‖z‖ := congrArg norm (Φ.apply_symm_apply (t,z))

/-- The actual restriction of a norm-preserving plane motion to the unit circle. -/
def restrictedMap (Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ) ∞ ℂ)
    (hn : ∀ (t : unitInterval) (z : ℂ), ‖Φ (t,z)‖ = ‖z‖)
    (q : unitInterval × Circle) : Circle :=
  ⟨Φ (q.1,(q.2 : ℂ)), by
    change Φ (q.1,(q.2 : ℂ)) ∈ Metric.sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr ((hn q.1 (q.2 : ℂ)).trans (Circle.norm_coe q.2))⟩

theorem restrictedMap_contMDiff (Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ) ∞ ℂ)
    (hn : ∀ (t : unitInterval) (z : ℂ), ‖Φ (t,z)‖ = ‖z‖) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) ∞ (restrictedMap Φ hn) := by
  exact (Φ.contMDiff.comp (contMDiff_fst.prodMk
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd))).codRestrict_sphere _

/-- Restriction is a genuine identity-starting circle diffeotopy, with a jointly smooth inverse. -/
def restrictDiffeotopy (Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ) ∞ ℂ)
    (hn : ∀ (t : unitInterval) (z : ℂ), ‖Φ (t,z)‖ = ‖z‖) :
    TauCeti.Diffeotopy (𝓡 1) ∞ Circle where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun q => (q.1, restrictedMap Φ hn q)
          invFun := fun q => (q.1, restrictedMap Φ.symm (norm_preserving_symm Φ hn) q)
          left_inv := fun q => Prod.ext rfl (Circle.ext (Φ.symm_apply_apply (q.1,(q.2 : ℂ))))
          right_inv := fun q => Prod.ext rfl (Circle.ext (Φ.apply_symm_apply (q.1,(q.2 : ℂ)))) }
      contMDiff_toFun := contMDiff_fst.prodMk (restrictedMap_contMDiff Φ hn)
      contMDiff_invFun := contMDiff_fst.prodMk
        (restrictedMap_contMDiff Φ.symm (norm_preserving_symm Φ hn)) }
  fst_apply := fun _ => rfl
  snd_apply_zero' := fun z => Circle.ext (Φ.apply_zero (z : ℂ))

/-- Every finite smooth collision-free stationary circle-node motion extends to
an actual circle diffeotopy, constructed from a compact tangent field and its ODE flow. -/
theorem exists_circlePointDiffeotopy {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t, Injective (p t))
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle,
      ∀ (t : unitInterval) (i : Fin n), Φ (t, p 0 i) = p (t : ℝ) i := by
  let Z := field p
  have hZ := field_contDiff hs hi
  have hc := field_hasCompactSupport hleft hright
  let Ψ := normedTimeDependentFlowDiffeotopy Z hZ hc
  have hn : ∀ (t : unitInterval) (z : ℂ), ‖Ψ (t,z)‖ = ‖z‖ := by
    intro t z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact normSq_flow_of_tangent Z hZ hc
      (fun q => ⟨radialBump q.2 * angularField p q, rfl⟩) (t : ℝ) z
  refine ⟨restrictDiffeotopy Ψ hn, ?_⟩
  intro t i
  apply Circle.ext
  change normedTimeDependentFlow Z hZ hc (t : ℝ) (node p i 0) = node p i (t : ℝ)
  exact normedTimeDependentFlow_eq_solution Z hZ hc (fun s => node_solves_field hs hi i s) rfl (t : ℝ)

end KnotHolonomy.Unknotting.DiagramEquivalence.CirclePointMotion



