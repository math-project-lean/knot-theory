import KnotHolonomy.Unknotting.DiagramEquivalence.CirclePointMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual relative motion of finite circle-node trajectories

Compact time and finitely many actual node trajectories give compact spatial
tracks, uniformly separated from a protected closed source set. An actual
smooth cutoff preserves the moving cardinal velocity on those tracks and
vanishes on a fixed open neighborhood of the protected set. Multiplying the
existing tangent field retains norm-square preservation and actual ODE flow.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCirclePointMotion

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

private theorem circleCoe_continuous : Continuous (fun z : Circle => (z : ℂ)) :=
  (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).continuous

section CompactTracks
variable {ι : Type*} {p : ℝ → ι → Circle}

/-- The literal finite union of actual node tracks during the compact time interval. -/
def nodeTrace (p : ℝ → ι → Circle) : Set ℂ :=
  ⋃ i : ι, (fun t : ℝ => (p t i : ℂ)) '' Icc (0 : ℝ) 1

def coreImage (B : Set Circle) : Set ℂ := (fun z : Circle => (z : ℂ)) '' B

theorem nodeTrace_isCompact [Fintype ι]
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i)) : IsCompact (nodeTrace p) := by
  apply isCompact_iUnion
  intro i
  exact isCompact_Icc.image (circleCoe_continuous.comp (hs i).continuous)

theorem coreImage_isCompact {B : Set Circle} (hB : IsClosed B) : IsCompact (coreImage B) :=
  hB.isCompact.image circleCoe_continuous

theorem node_mem_trace (i : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p t i : ℂ) ∈ nodeTrace p :=
  mem_iUnion.mpr ⟨i, t, ht, rfl⟩

/-- Stationarity outside the window makes every all-time node value belong to the compact track. -/
theorem node_mem_trace_all
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1)
    (t : ℝ) (i : ι) : (p t i : ℂ) ∈ nodeTrace p := by
  by_cases ht0 : t ≤ 0
  · rw [hleft t ht0]
    exact node_mem_trace i ⟨le_rfl, by norm_num⟩
  by_cases ht1 : 1 ≤ t
  · rw [hright t ht1]
    exact node_mem_trace i ⟨by norm_num, le_rfl⟩
  exact node_mem_trace i ⟨(lt_of_not_ge ht0).le, (lt_of_not_ge ht1).le⟩

/-- Injectivity is only required on the compact time window; stationarity supplies all other times. -/
theorem injective_all_of_stationary
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∀ t, Injective (p t) := by
  intro t
  by_cases ht0 : t ≤ 0
  · rw [hleft t ht0]
    exact hi 0 ⟨le_rfl, by norm_num⟩
  by_cases ht1 : 1 ≤ t
  · rw [hright t ht1]
    exact hi 1 ⟨by norm_num, le_rfl⟩
  exact hi t ⟨(lt_of_not_ge ht0).le, (lt_of_not_ge ht1).le⟩

theorem nodeTrace_disjoint_core {B : Set Circle}
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B) : Disjoint (nodeTrace p) (coreImage B) := by
  apply Set.disjoint_left.mpr
  intro z hz hb
  obtain ⟨i, t, ht, htz⟩ := mem_iUnion.mp hz
  obtain ⟨b, hb, hbz⟩ := hb
  have he : p t i = b := Circle.ext (htz.trans hbz.symm)
  exact havoid t ht i (by simpa only [he] using hb)

/-- Positive uniform separation is derived from actual compact node tracks and the closed core. -/
theorem exists_uniform_separation [Fintype ι]
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    {B : Set Circle} (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ b ∈ B,
      ε < dist (p t i : ℂ) (b : ℂ) := by
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist
    (nodeTrace_isCompact hs) (coreImage_isCompact hB).isClosed (nodeTrace_disjoint_core havoid)
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro t ht i b hb
  have he := hsep (p t i : ℂ) (node_mem_trace i ht) (b : ℂ) ⟨b, hb, rfl⟩
  have he' : r < nndist (p t i : ℂ) (b : ℂ) :=
    ENNReal.coe_lt_coe.mp (by simpa only [edist_nndist] using he)
  exact_mod_cast he'

/-- A genuine smooth cutoff equals one at every node, and zero on one fixed open core neighborhood. -/
theorem exists_source_cutoff [Fintype ι]
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∃ U : Set Circle, IsOpen U ∧ B ⊆ U ∧
        (∀ t i, χ (p t i : ℂ) = 1) ∧ (∀ z ∈ U, χ (z : ℂ) = 0) := by
  have htrace := nodeTrace_isCompact hs
  have hcore := (coreImage_isCompact hB).isClosed
  have hsub : nodeTrace p ⊆ (coreImage B)ᶜ := by
    intro z hz hzB
    exact (Set.disjoint_left.mp (nodeTrace_disjoint_core havoid)) hz hzB
  obtain ⟨K, hK, hKclosed, hTK, hKB⟩ :=
    exists_compact_closed_between htrace hcore.isOpen_compl hsub
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) htrace.isClosed hTK (n := (⊤ : ℕ∞))
  let U : Set Circle := (fun z : Circle => (z : ℂ)) ⁻¹' Kᶜ
  have hc : HasCompactSupport (χ : ℂ → ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro z hz
    by_contra hzK
    exact hz (hχzero z hzK)
  refine ⟨χ, χ.contMDiff.contDiff, hc, U, hKclosed.isOpen_compl.preimage circleCoe_continuous, ?_, ?_, ?_⟩
  · intro z hz
    change (z : ℂ) ∉ K
    exact fun hzK => hKB hzK ⟨z, hz, rfl⟩
  · intro t i
    exact hχone.self_of_nhdsSet _ (node_mem_trace_all hleft hright t i)
  · intro z hz
    exact hχzero z hz
end CompactTracks

section FiniteField
variable {n : ℕ} {p : ℝ → Fin n → Circle}

/-- The actual relative compact tangent field, constructed by cutting off the original cardinal velocity. -/
theorem exists_relative_compact_tangent_field
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ Z : ℝ × ℂ → ℂ, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      (∀ q : ℝ × ℂ, ∃ r : ℝ, Z q = r • (Complex.I * q.2)) ∧
      (∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ z, Z (t, z) = 0) ∧
      ∃ U : Set Circle, IsOpen U ∧ B ⊆ U ∧
        (∀ t z, z ∈ U → Z (t, (z : ℂ)) = 0) ∧
        ∀ i t, HasDerivAt (CirclePointMotion.node p i) (Z (t, CirclePointMotion.node p i t)) t := by
  have hiAll := injective_all_of_stationary hi hleft hright
  obtain ⟨χ, hχ, _, U, hU, hBU, hχone, hχzero⟩ := exists_source_cutoff hs B hB havoid hleft hright
  let Z : ℝ × ℂ → ℂ := fun q => χ q.2 • CirclePointMotion.field p q
  have hZ : ContDiff ℝ ∞ Z :=
    (hχ.comp contDiff_snd).smul (CirclePointMotion.field_contDiff hs hiAll)
  have hc : HasCompactSupport Z := by
    apply HasCompactSupport.of_support_subset_isCompact (CirclePointMotion.field_hasCompactSupport hleft hright)
    intro q hq
    by_contra hnot
    apply hq
    simp only [Z, image_eq_zero_of_notMem_tsupport hnot, smul_zero]
  refine ⟨Z, hZ, hc, ?_, ?_, U, hU, hBU, ?_, ?_⟩
  · intro q
    exact ⟨χ q.2 * (CirclePointMotion.radialBump q.2 * CirclePointMotion.angularField p q),
      by simp only [Z, CirclePointMotion.field, smul_smul]⟩
  · intro t ht z
    simp only [Z, CirclePointMotion.field,
      CirclePointMotion.angularField_eq_zero_outside hleft hright ht, mul_zero, zero_smul, smul_zero]
  · intro t z hz
    simp only [Z, hχzero z hz, zero_smul]
  · intro i t
    have hχnode : χ (CirclePointMotion.node p i t) = 1 := hχone t i
    simpa only [Z, hχnode, one_smul] using CirclePointMotion.node_solves_field hs hiAll i t
end FiniteField

section GlobalFlow
variable (Z : ℝ × ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (hc : HasCompactSupport Z)
variable (htan : ∀ q : ℝ × ℂ, ∃ r : ℝ, Z q = r • (Complex.I * q.2))

/-- The actual global real-time flow preserves every centered circle. -/
theorem flow_norm (htan : ∀ q : ℝ × ℂ, ∃ r : ℝ, Z q = r • (Complex.I * q.2)) (t : ℝ) (z : ℂ) : ‖normedTimeDependentFlow Z hZ hc t z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact CirclePointMotion.normSq_flow_of_tangent Z hZ hc htan t z

/-- The verified actual real-time inverse also preserves every centered circle. -/
theorem inverse_norm (htan : ∀ q : ℝ × ℂ, ∃ r : ℝ, Z q = r • (Complex.I * q.2)) (t : ℝ) (z : ℂ) : ‖normedTimeDependentInverse Z hZ hc t z‖ = ‖z‖ := by
  calc
    ‖normedTimeDependentInverse Z hZ hc t z‖ =
        ‖normedTimeDependentFlow Z hZ hc t (normedTimeDependentInverse Z hZ hc t z)‖ :=
      (flow_norm Z hZ hc htan t _).symm
    _ = ‖z‖ := congrArg norm (normedTimeDependentFlow_inverse Z hZ hc t z)

/-- The literal restriction of the actual forward flow for all real times. -/
def circleFlow (q : ℝ × Circle) : Circle :=
  ⟨normedTimeDependentFlow Z hZ hc q.1 (q.2 : ℂ),
    mem_sphere_zero_iff_norm.mpr ((flow_norm Z hZ hc htan q.1 (q.2 : ℂ)).trans (Circle.norm_coe q.2))⟩

/-- The literal restriction of the actual inverse flow for all real times. -/
def circleInverse (q : ℝ × Circle) : Circle :=
  ⟨normedTimeDependentInverse Z hZ hc q.1 (q.2 : ℂ),
    mem_sphere_zero_iff_norm.mpr ((inverse_norm Z hZ hc htan q.1 (q.2 : ℂ)).trans (Circle.norm_coe q.2))⟩

theorem circleFlow_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (circleFlow Z hZ hc htan) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × Circle => (q.1, (q.2 : ℂ))) :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  exact ((normedTimeDependentFlow_contDiff Z hZ hc).comp_contMDiff hp).codRestrict_sphere _

theorem circleInverse_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (circleInverse Z hZ hc htan) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × Circle => (q.1, (q.2 : ℂ))) :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  exact ((normedTimeDependentInverse_contDiff Z hZ hc).comp_contMDiff hp).codRestrict_sphere _

/-- Every real-time slice is a genuine smooth circle diffeomorphism. -/
def flowDiffeomorph (t : ℝ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv :=
    { toFun := fun z => circleFlow Z hZ hc htan (t, z)
      invFun := fun z => circleInverse Z hZ hc htan (t, z)
      left_inv := fun z => Circle.ext (normedTimeDependentInverse_flow Z hZ hc t (z : ℂ))
      right_inv := fun z => Circle.ext (normedTimeDependentFlow_inverse Z hZ hc t (z : ℂ)) }
  contMDiff_toFun := (circleFlow_contMDiff Z hZ hc htan).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (circleInverse_contMDiff Z hZ hc htan).comp (contMDiff_const.prodMk contMDiff_id)

theorem flowDiffeomorph_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => flowDiffeomorph Z hZ hc htan q.1 q.2) :=
  circleFlow_contMDiff Z hZ hc htan

theorem flowDiffeomorph_symm_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => (flowDiffeomorph Z hZ hc htan q.1).symm q.2) :=
  circleInverse_contMDiff Z hZ hc htan

@[simp] theorem flowDiffeomorph_zero (z : Circle) : flowDiffeomorph Z hZ hc htan 0 z = z :=
  Circle.ext (normedTimeDependentFlow_zero Z hZ hc (z : ℂ))

omit htan in
/-- A derivative-zero past interval, followed by continuity at its endpoint, gives actual stationary flow. -/
theorem flow_stationary_left
    (hstop : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ z, Z (t, z) = 0)
    (z : ℂ) {t : ℝ} (ht : t ≤ 0) :
    normedTimeDependentFlow Z hZ hc t z = normedTimeDependentFlow Z hZ hc 0 z := by
  let f : ℝ → ℂ := fun s => normedTimeDependentFlow Z hZ hc s z
  have hf : Differentiable ℝ f := fun s => (normedTimeDependentFlow_hasDerivAt Z hZ hc z s).differentiableAt
  have hd : (Iio (0 : ℝ)).EqOn (deriv f) 0 := by
    intro s hs
    have hout : s ∉ Icc (0 : ℝ) 1 := fun h => (not_le_of_gt hs) h.1
    exact (normedTimeDependentFlow_hasDerivAt Z hZ hc z s).deriv.trans (hstop s hout (f s))
  obtain ⟨c, hcst⟩ := (isOpen_Iio : IsOpen (Iio (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Iio (0 : ℝ)).isPreconnected hf.differentiableOn hd
  have hclosure : closure (Iio (0 : ℝ)) ⊆ {s | f s = c} :=
    closure_minimal hcst (isClosed_eq hf.continuous continuous_const)
  exact (hclosure (by simpa only [closure_Iio, mem_Iic] using ht)).trans
    (hclosure (by simp)).symm

omit htan in
/-- Future stationarity is proved at the endpoint by continuity, without changing the time parameter. -/
theorem flow_stationary_right
    (hstop : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ z, Z (t, z) = 0)
    (z : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    normedTimeDependentFlow Z hZ hc t z = normedTimeDependentFlow Z hZ hc 1 z := by
  let f : ℝ → ℂ := fun s => normedTimeDependentFlow Z hZ hc s z
  have hf : Differentiable ℝ f := fun s => (normedTimeDependentFlow_hasDerivAt Z hZ hc z s).differentiableAt
  have hd : (Ioi (1 : ℝ)).EqOn (deriv f) 0 := by
    intro s hs
    have hout : s ∉ Icc (0 : ℝ) 1 := fun h => (not_le_of_gt hs) h.2
    exact (normedTimeDependentFlow_hasDerivAt Z hZ hc z s).deriv.trans (hstop s hout (f s))
  obtain ⟨c, hcst⟩ := (isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Ioi (1 : ℝ)).isPreconnected hf.differentiableOn hd
  have hclosure : closure (Ioi (1 : ℝ)) ⊆ {s | f s = c} :=
    closure_minimal hcst (isClosed_eq hf.continuous continuous_const)
  exact (hclosure (by simpa only [closure_Ioi, mem_Ici] using ht)).trans
    (hclosure (by simp)).symm
end GlobalFlow

abbrev CircleDiffeomorphism := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

private theorem exists_relative_circleFamily_fin {n : ℕ} {p : ℝ → Fin n → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ ρ : ℝ → CircleDiffeomorphism,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => ρ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => (ρ q.1).symm q.2) ∧
      (∀ z, ρ 0 z = z) ∧ (∀ t, t ≤ 0 → ρ t = ρ 0) ∧ (∀ t, 1 ≤ t → ρ t = ρ 1) ∧
      (∀ t i, ρ t (p 0 i) = p t i) ∧
      ∃ U : Set Circle, IsOpen U ∧ B ⊆ U ∧ ∀ t z, z ∈ U → ρ t z = z := by
  obtain ⟨Z, hZ, hc, htan, hstop, U, hU, hBU, hcore, htraj⟩ :=
    exists_relative_compact_tangent_field hs hi B hB havoid hleft hright
  let ρ := flowDiffeomorph Z hZ hc htan
  refine ⟨ρ, flowDiffeomorph_contMDiff Z hZ hc htan,
    flowDiffeomorph_symm_contMDiff Z hZ hc htan, flowDiffeomorph_zero Z hZ hc htan,
    ?_, ?_, ?_, U, hU, hBU, ?_⟩
  · intro t ht
    apply DFunLike.ext
    intro z
    apply Circle.ext
    exact flow_stationary_left Z hZ hc hstop (z : ℂ) ht
  · intro t ht
    apply DFunLike.ext
    intro z
    apply Circle.ext
    exact flow_stationary_right Z hZ hc hstop (z : ℂ) ht
  · intro t i
    apply Circle.ext
    exact normedTimeDependentFlow_eq_solution Z hZ hc (fun s => htraj i s) rfl t
  · intro t z hz
    apply Circle.ext
    apply normedTimeDependentFlow_eq_solution Z hZ hc (γ := fun _ => (z : ℂ))
    · intro s
      rw [hcore s z hz]
      exact hasDerivAt_const s (z : ℂ)
    · rfl

/-- Actual finite smooth stationary node paths avoiding a closed source core extend to an
all-real-time family of genuine circle diffeomorphisms. The family and its inverse are jointly
smooth, stationary outside the original time window, and fix an open neighborhood of the core. -/
theorem exists_relative_circleFamily {ι : Type*} [Fintype ι] {p : ℝ → ι → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ ρ : ℝ → CircleDiffeomorphism,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => ρ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => (ρ q.1).symm q.2) ∧
      (∀ z, ρ 0 z = z) ∧ (∀ t, t ≤ 0 → ρ t = ρ 0) ∧ (∀ t, 1 ≤ t → ρ t = ρ 1) ∧
      (∀ t i, ρ t (p 0 i) = p t i) ∧
      ∃ U : Set Circle, IsOpen U ∧ B ⊆ U ∧ ∀ t z, z ∈ U → ρ t z = z := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : ℝ → Fin (Fintype.card ι) → Circle := fun t j => p t (e.symm j)
  have hqs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => q t j) := fun j => hs (e.symm j)
  have hqi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (q t) := fun t ht => (hi t ht).comp e.symm.injective
  have hql : ∀ t, t ≤ 0 → q t = q 0 :=
    fun t ht => funext (fun j => congrFun (hleft t ht) (e.symm j))
  have hqr : ∀ t, 1 ≤ t → q t = q 1 :=
    fun t ht => funext (fun j => congrFun (hright t ht) (e.symm j))
  obtain ⟨ρ, hρ, hρi, hρ0, hρl, hρr, htrack, U, hU, hBU, hfix⟩ :=
    exists_relative_circleFamily_fin hqs hqi B hB (fun t ht j => havoid t ht (e.symm j)) hql hqr
  refine ⟨ρ, hρ, hρi, hρ0, hρl, hρr, ?_, U, hU, hBU, hfix⟩
  intro t i
  simpa only [q, Equiv.symm_apply_apply] using htrack t (e i)

/-- Restrict an actual global smooth diffeomorphism family, with actual jointly smooth inverse,
to the unit interval without changing its time parameter. -/
def familyDiffeotopy (ρ : ℝ → CircleDiffeomorphism)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => ρ q.1 q.2))
    (hρi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => (ρ q.1).symm q.2))
    (hρ0 : ∀ z, ρ 0 z = z) : TauCeti.Diffeotopy (𝓡 1) ∞ Circle := by
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : unitInterval × Circle => (q.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : unitInterval × Circle => ((q.1 : ℝ), q.2)) := ht.prodMk contMDiff_snd
  exact {
    toDiffeomorph := {
      toEquiv := {
        toFun := fun q => (q.1, ρ (q.1 : ℝ) q.2)
        invFun := fun q => (q.1, (ρ (q.1 : ℝ)).symm q.2)
        left_inv := fun q => Prod.ext rfl ((ρ (q.1 : ℝ)).symm_apply_apply q.2)
        right_inv := fun q => Prod.ext rfl ((ρ (q.1 : ℝ)).apply_symm_apply q.2) }
      contMDiff_toFun := contMDiff_fst.prodMk (hρ.comp hp)
      contMDiff_invFun := contMDiff_fst.prodMk (hρi.comp hp) }
    fst_apply := fun _ => rfl
    snd_apply_zero' := hρ0 }

/-- A genuine identity-starting circle diffeotopy follows the actual nodes and fixes a full open core neighborhood. -/
theorem exists_relative_circlePointDiffeotopy_with_neighborhood
    {ι : Type*} [Fintype ι] {p : ℝ → ι → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle, ∃ U : Set Circle, IsOpen U ∧ B ⊆ U ∧
      (∀ (t : unitInterval) i, Φ (t, p 0 i) = p (t : ℝ) i) ∧
      (∀ (t : unitInterval) z, z ∈ U → Φ (t, z) = z) := by
  obtain ⟨ρ, hρ, hρi, hρ0, _, _, htrack, U, hU, hBU, hfix⟩ :=
    exists_relative_circleFamily hs hi B hB havoid hleft hright
  exact ⟨familyDiffeotopy ρ hρ hρi hρ0, U, hU, hBU, (fun t i => htrack (t : ℝ) i), (fun t z hz => hfix (t : ℝ) z hz)⟩

/-- The requested protected-core circle diffeotopy, constructed from the actual relative tangent flow. -/
theorem exists_relative_circlePointDiffeotopy
    {ι : Type*} [Fintype ι] {p : ℝ → ι → Circle}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => p t i))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (p t))
    (B : Set Circle) (hB : IsClosed B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B)
    (hleft : ∀ t, t ≤ 0 → p t = p 0) (hright : ∀ t, 1 ≤ t → p t = p 1) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle,
      (∀ (t : unitInterval) i, Φ (t, p 0 i) = p (t : ℝ) i) ∧
      (∀ (t : unitInterval) z, z ∈ B → Φ (t, z) = z) := by
  obtain ⟨Φ, U, hU, hBU, htrack, hfix⟩ :=
    exists_relative_circlePointDiffeotopy_with_neighborhood hs hi B hB havoid hleft hright
  exact ⟨Φ, htrack, fun t z hz => hfix t z (hBU hz)⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCirclePointMotion



