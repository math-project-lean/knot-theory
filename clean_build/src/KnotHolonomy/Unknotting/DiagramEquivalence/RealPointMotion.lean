import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual real-source motion of finitely many points, relative to fixed collars

A cardinal interpolation formula gives the actual node velocities. Compactness
of the node traces constructs a smooth spatial cutoff disjoint from any
specified closed collar. The compact time-dependent field has a genuine global
ODE flow and smooth inverse. No source-motion existence is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RealPointMotion

section GlobalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z) (hc : HasCompactSupport Z)

/-- Actual global time slices of a compactly supported time-dependent field. -/
def flowDiffeomorph (t : ℝ) : E ≃ₘ[ℝ] E where
  toEquiv := {
    toFun := normedTimeDependentFlow Z hZ hc t
    invFun := normedTimeDependentInverse Z hZ hc t
    left_inv := normedTimeDependentInverse_flow Z hZ hc t
    right_inv := normedTimeDependentFlow_inverse Z hZ hc t }
  contMDiff_toFun := ((normedTimeDependentFlow_contDiff Z hZ hc).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((normedTimeDependentInverse_contDiff Z hZ hc).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

theorem flowDiffeomorph_contDiff :
    ContDiff ℝ ∞ (fun q : ℝ × E => flowDiffeomorph Z hZ hc q.1 q.2) :=
  normedTimeDependentFlow_contDiff Z hZ hc

theorem flowDiffeomorph_inverse_contDiff :
    ContDiff ℝ ∞ (fun q : ℝ × E => (flowDiffeomorph Z hZ hc q.1).symm q.2) :=
  normedTimeDependentInverse_contDiff Z hZ hc

@[simp] theorem flowDiffeomorph_zero (x : E) : flowDiffeomorph Z hZ hc 0 x = x :=
  normedTimeDependentFlow_zero Z hZ hc x

/-- The protected set is fixed for every real time by uniqueness of the
actual constant ODE solution. -/
theorem flowDiffeomorph_fixed {B : Set E}
    (hzero : ∀ t x, x ∈ B → Z (t, x) = 0) (t : ℝ) (x : E) (hx : x ∈ B) :
    flowDiffeomorph Z hZ hc t x = x := by
  apply normedTimeDependentFlow_eq_solution Z hZ hc (γ := fun _ => x)
  · intro s
    rw [hzero s x hx]
    exact hasDerivAt_const s x
  · rfl

/-- Zero velocity on the past half-line and continuity give exact
stationarity up to and including time zero. -/
theorem flow_stationary_left
    (hstop : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ x, Z (t, x) = 0)
    (x : E) {t : ℝ} (ht : t ≤ 0) :
    normedTimeDependentFlow Z hZ hc t x = normedTimeDependentFlow Z hZ hc 0 x := by
  let f : ℝ → E := fun s => normedTimeDependentFlow Z hZ hc s x
  have hf : Differentiable ℝ f := fun s => (normedTimeDependentFlow_hasDerivAt Z hZ hc x s).differentiableAt
  have hd : (Iio (0 : ℝ)).EqOn (deriv f) 0 := by
    intro s hs
    have hout : s ∉ Icc (0 : ℝ) 1 := fun h => (not_le_of_gt hs) h.1
    exact (normedTimeDependentFlow_hasDerivAt Z hZ hc x s).deriv.trans (hstop s hout (f s))
  obtain ⟨c, hcst⟩ := (isOpen_Iio : IsOpen (Iio (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Iio (0 : ℝ)).isPreconnected hf.differentiableOn hd
  have hclosure : closure (Iio (0 : ℝ)) ⊆ {s | f s = c} :=
    closure_minimal hcst (isClosed_eq hf.continuous continuous_const)
  exact (hclosure (by simpa only [closure_Iio, mem_Iic] using ht)).trans
    (hclosure (by simp)).symm

theorem flow_stationary_right
    (hstop : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ x, Z (t, x) = 0)
    (x : E) {t : ℝ} (ht : 1 ≤ t) :
    normedTimeDependentFlow Z hZ hc t x = normedTimeDependentFlow Z hZ hc 1 x := by
  let f : ℝ → E := fun s => normedTimeDependentFlow Z hZ hc s x
  have hf : Differentiable ℝ f := fun s => (normedTimeDependentFlow_hasDerivAt Z hZ hc x s).differentiableAt
  have hd : (Ioi (1 : ℝ)).EqOn (deriv f) 0 := by
    intro s hs
    have hout : s ∉ Icc (0 : ℝ) 1 := fun h => (not_le_of_gt hs) h.2
    exact (normedTimeDependentFlow_hasDerivAt Z hZ hc x s).deriv.trans (hstop s hout (f s))
  obtain ⟨c, hcst⟩ := (isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Ioi (1 : ℝ)).isPreconnected hf.differentiableOn hd
  have hclosure : closure (Ioi (1 : ℝ)) ⊆ {s | f s = c} :=
    closure_minimal hcst (isClosed_eq hf.continuous continuous_const)
  exact (hclosure (by simpa only [closure_Ioi, mem_Ici] using ht)).trans
    (hclosure (by simp)).symm
end GlobalFlow

section Nodes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basis (p : ℝ → ι → ℝ) (i : ι) (t x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (x - p t j) / (p t i - p t j)

@[simp] theorem basis_self {p : ℝ → ι → ℝ}
    (hi : ∀ t, Injective (p t)) (i : ι) (t : ℝ) : basis p i t (p t i) = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  apply div_self
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hi t h).symm)

@[simp] theorem basis_other (p : ℝ → ι → ℝ) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    basis p i t (p t j) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  simp

theorem basis_contDiff {p : ℝ → ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i)) (hi : ∀ t, Injective (p t)) (i : ι) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => basis p i q.1 q.2) := by
  apply contDiff_prod
  intro j hj
  apply (contDiff_snd.sub ((hs j).comp contDiff_fst)).div
    (((hs i).comp contDiff_fst).sub ((hs j).comp contDiff_fst))
  intro q
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hi q.1 h).symm)

/-- Literal cardinal interpolation of the actual real node derivatives. -/
def rawField (p : ℝ → ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑ i, deriv (fun t => p t i) q.1 * basis p i q.1 q.2

theorem rawField_contDiff {p : ℝ → ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i)) (hi : ∀ t, Injective (p t)) :
    ContDiff ℝ ∞ (rawField p) := by
  apply ContDiff.sum
  intro i _
  exact (((contDiff_infty_iff_deriv.mp (hs i)).2).comp contDiff_fst).mul
    (basis_contDiff hs hi i)

@[simp] theorem rawField_node {p : ℝ → ι → ℝ}
    (hi : ∀ t, Injective (p t)) (i : ι) (t : ℝ) :
    rawField p (t, p t i) = deriv (fun s => p s i) t := by
  unfold rawField
  rw [Finset.sum_eq_single i]
  · rw [basis_self hi, mul_one]
  · intro j _ hji
    rw [basis_other p hji, mul_zero]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem node_deriv_zero_outside {p : ℝ → ι → ℝ}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    (i : ι) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv (fun s => p s i) t = 0 := by
  rcases not_and_or.mp ht with hn | hp
  · have ht0 : t < 0 := lt_of_not_ge hn
    have he : (fun s => p s i) =ᶠ[𝓝 t] (fun _ => p 0 i) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact congrFun (hleft s hs.le) i
    exact ((hasDerivAt_const t (p 0 i)).congr_of_eventuallyEq he).deriv
  · have ht1 : 1 < t := lt_of_not_ge hp
    have he : (fun s => p s i) =ᶠ[𝓝 t] (fun _ => p 1 i) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      exact congrFun (hright s hs.le) i
    exact ((hasDerivAt_const t (p 1 i)).congr_of_eventuallyEq he).deriv

theorem rawField_zero_outside {p : ℝ → ι → ℝ}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (x : ℝ) : rawField p (t, x) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [node_deriv_zero_outside hleft hright i ht, zero_mul]

/-- Actual compact trace of the finite node motion. -/
def nodeTrace (p : ℝ → ι → ℝ) : Set ℝ :=
  ⋃ i, (fun t => p t i) '' Icc (0 : ℝ) 1

omit [DecidableEq ι] in
theorem nodeTrace_isCompact {p : ℝ → ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i)) : IsCompact (nodeTrace p) :=
  isCompact_iUnion (fun i => isCompact_Icc.image (hs i).continuous)

omit [Fintype ι] [DecidableEq ι] in
theorem node_mem_trace {p : ℝ → ι → ℝ}
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    (i : ι) (t : ℝ) : p t i ∈ nodeTrace p := by
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  by_cases ht0 : t ≤ 0
  · exact ⟨0, by norm_num, congrFun (hleft t ht0) i |>.symm⟩
  · by_cases ht1 : 1 ≤ t
    · exact ⟨1, by norm_num, congrFun (hright t ht1) i |>.symm⟩
    · exact ⟨t, ⟨(lt_of_not_ge ht0).le, (lt_of_not_ge ht1).le⟩, rfl⟩

/-- A genuine compactly supported field follows the nodes and vanishes on a
specified disjoint closed collar. Its existence follows from actual traces,
smooth cutoffs, and the cardinal interpolation formula. -/
theorem exists_relative_node_field {p : ℝ → ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i)) (hi : ∀ t, Injective (p t))
    (B : Set ℝ) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ Z : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      (∀ t x, x ∈ B → Z (t, x) = 0) ∧
      (∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ x, Z (t, x) = 0) ∧
      ∀ t i, HasDerivAt (fun s => p s i) (Z (t, p t i)) t := by
  have hT := nodeTrace_isCompact hs
  have hTB : nodeTrace p ⊆ Bᶜ := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact havoid t ht i
  obtain ⟨L, hL, hLc, hTL, hLB⟩ :=
    exists_compact_closed_between hT hB.isOpen_compl hTB
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ)
      hT.isClosed hTL (n := (⊤ : ℕ∞))
  let Z : ℝ × ℝ → ℝ := fun q => ψ q.2 * rawField p q
  have hZ : ContDiff ℝ ∞ Z :=
    (ψ.contMDiff.contDiff.comp contDiff_snd).mul (rawField_contDiff hs hi)
  have hstop : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ x, Z (t, x) = 0 := by
    intro t ht x
    simp only [Z, rawField_zero_outside hleft hright ht x, mul_zero]
  have hsupport : support Z ⊆ Icc (0 : ℝ) 1 ×ˢ L := by
    rintro ⟨t, x⟩ hz
    constructor
    · by_contra ht
      exact hz (hstop t ht x)
    · by_contra hx
      apply hz
      simp only [Z, hψzero x hx, zero_mul]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hL)
    hsupport, ?_, hstop, ?_⟩
  · intro t x hx
    have hxL : x ∉ L := fun h => hLB h hx
    simp only [Z, hψzero x hxL, zero_mul]
  · intro t i
    have hψ : ψ (p t i) = 1 :=
      hψone.self_of_nhdsSet _ (node_mem_trace hleft hright i t)
    simp only [Z, hψ, one_mul, rawField_node hi]
    exact ((hs i).differentiable (by simp) t).hasDerivAt

end Nodes

/-- Actual smooth real source diffeomorphisms track all finite nodes,
preserve the original time, and fix the requested collar pointwise. -/
theorem exists_relative_realFamily
    {ι : Type*} [Fintype ι] {p : ℝ → ι → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i)) (hi : ∀ t, Injective (p t))
    (B : Set ℝ) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ ρ : ℝ → (ℝ ≃ₘ[ℝ] ℝ),
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => ρ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => (ρ q.1).symm q.2) ∧
      (∀ x, ρ 0 x = x) ∧
      (∀ t, t ≤ 0 → ρ t = ρ 0) ∧ (∀ t, 1 ≤ t → ρ t = ρ 1) ∧
      (∀ t i, ρ t (p 0 i) = p t i) ∧
      (∀ t x, x ∈ B → ρ t x = x) := by
  classical
  obtain ⟨Z, hZ, hc, hcore, hstop, htraj⟩ :=
    exists_relative_node_field hs hi B hB havoid hleft hright
  refine ⟨flowDiffeomorph Z hZ hc, flowDiffeomorph_contDiff Z hZ hc,
    flowDiffeomorph_inverse_contDiff Z hZ hc, flowDiffeomorph_zero Z hZ hc, ?_, ?_, ?_, ?_⟩
  · intro t ht
    ext x
    exact flow_stationary_left Z hZ hc hstop x ht
  · intro t ht
    ext x
    exact flow_stationary_right Z hZ hc hstop x ht
  · intro t i
    exact normedTimeDependentFlow_eq_solution Z hZ hc (fun s => htraj s i) rfl t
  · intro t x hx
    exact flowDiffeomorph_fixed Z hZ hc hcore t x hx

end KnotHolonomy.Unknotting.DiagramEquivalence.RealPointMotion

