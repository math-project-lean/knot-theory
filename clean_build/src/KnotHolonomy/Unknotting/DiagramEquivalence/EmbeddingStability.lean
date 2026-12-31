import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-parameter stability of actual smooth circle embeddings

For a jointly smooth family `F : P × Circle → E`, a genuine smooth embedding
at one parameter remains a genuine smooth embedding on a parameter neighborhood.
Both `P` and `E` may be any finite-dimensional real normed spaces.

The differential of the total coordinate map `(p,u) ↦ (p,F(p,u))` is injective
at each point of the base slice. Actual immersion charts yield common local
injectivity neighborhoods. Injectivity of linear maps is open, giving regularity
on those neighborhoods as well. Compactness of `Circle × Circle` then makes
slice injectivity uniform; compactness of `Circle` makes regularity uniform.
The resulting immersions are topological embeddings by compactness.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- Uniform local injectivity and compactness promote injectivity of one slice
into injectivity of every sufficiently nearby slice. -/
theorem eventually_injective_of_locally_injective
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {F : P × X → Y} {p₀ : P} (hF : Continuous F)
    (hbase : Injective (fun x => F (p₀, x)))
    (hlocal : ∀ x : X, ∃ U ∈ 𝓝 (p₀, x),
      ∀ p a b, (p, a) ∈ U → (p, b) ∈ U → F (p, a) = F (p, b) → a = b) :
    ∀ᶠ p in 𝓝 p₀, Injective (fun x => F (p, x)) := by
  have hpoint : ∀ z : X × X, ∀ᶠ q : P × (X × X) in 𝓝 (p₀, z),
      F (q.1, q.2.1) = F (q.1, q.2.2) → q.2.1 = q.2.2 := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · subst b
      obtain ⟨U, hU, hinj⟩ := hlocal a
      have h₁ : Continuous (fun q : P × (X × X) => (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : P × (X × X) => (q.1, q.2.2)) := by fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      exact hinj q.1 q.2.1 q.2.2 hq₁ hq₂
    · have hne : F (p₀, a) ≠ F (p₀, b) := fun h => hab (hbase h)
      have h₁ : Continuous (fun q : P × (X × X) => F (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : P × (X × X) => F (q.1, q.2.2)) := by fun_prop
      filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hne] with q hq
      exact fun h => False.elim (hq h)
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (P := fun p z => F (p, z.1) = F (p, z.2) → z.1 = z.2)
    (fun z (_ : z ∈ (univ : Set (X × X))) => hpoint z)] with p hp
  exact fun a b hab => hp (a, b) (mem_univ _) hab

/-- Injective differential gives actual local injectivity in finite dimensions. -/
theorem exists_injOn_nhds_of_injective_fderiv
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : A → E} {a : A}
    (hg : ContDiff ℝ ∞ g) (hinj : Injective (fderiv ℝ g a)) :
    ∃ U ∈ 𝓝 a, InjOn g U := by
  let h := isImmersionAt_of_injective_fderiv hg a hinj
  refine ⟨h.domChart.source, h.domChart.open_source.mem_nhds h.mem_domChart_source, ?_⟩
  intro u hu v hv huv
  apply h.domChart.injOn hu hv
  suffices heq : h.equiv (h.domChart u, 0) = h.equiv (h.domChart v, 0) from
    congrArg Prod.fst (h.equiv.injective heq)
  have h₁ := h.writtenInCharts (show h.domChart u ∈ (h.domChart.extend 𝓘(ℝ, A)).target by
    simpa [mfld_simps] using h.domChart.map_source hu)
  have h₂ := h.writtenInCharts (show h.domChart v ∈ (h.domChart.extend 𝓘(ℝ, A)).target by
    simpa [mfld_simps] using h.domChart.map_source hv)
  have h₁' : h.codChart (g u) = h.equiv (h.domChart u, 0) := by
    simpa [mfld_simps, h.domChart.left_inv hu] using h₁
  have h₂' : h.codChart (g v) = h.equiv (h.domChart v, 0) := by
    simpa [mfld_simps, h.domChart.left_inv hv] using h₂
  exact h₁'.symm.trans ((congrArg h.codChart huv).trans h₂')

section NormedParameters
variable {P A E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
private theorem fderiv_parameter_slice {g : P × A → E} (hg : ContDiff ℝ ∞ g)
    (p : P) (u : A) :
    fderiv ℝ (fun v => g (p, v)) u =
      (fderiv ℝ g (p, u)).comp (ContinuousLinearMap.inr ℝ P A) := by
  exact ((hg.differentiable (by simp) (p, u)).hasFDerivAt.comp u
    ((hasFDerivAt_const p u).prodMk (hasFDerivAt_id u))).fderiv

/-- A regular parameterized map has a common local injectivity neighborhood
and nearby injective slice differentials. -/
theorem parameterized_local_injective_of_injective_fderiv
    {g : P × A → E} {p₀ : P} {a : A} (hg : ContDiff ℝ ∞ g)
    (hbase : Injective (fderiv ℝ (fun u => g (p₀, u)) a)) :
    ∃ U ∈ 𝓝 (p₀, a),
      (∀ p u v, (p, u) ∈ U → (p, v) ∈ U → g (p, u) = g (p, v) → u = v) ∧
      (∀ z ∈ U, Injective (fderiv ℝ (fun u => g (z.1, u)) z.2)) := by
  let D : P × A → (A →L[ℝ] E) := fun z =>
    (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ P A)
  have hD : Continuous D := (hg.continuous_fderiv (by simp)).clm_comp_const _
  have hD₀ : Injective (D (p₀, a)) := by
    simpa only [D, ← fderiv_parameter_slice hg] using hbase
  have hreg : {z | Injective (D z)} ∈ 𝓝 (p₀, a) :=
    (ContinuousLinearMap.isOpen_injective.preimage hD).mem_nhds hD₀
  let G : P × A → P × E := fun z => (z.1, g z)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hg
  have hGderiv : fderiv ℝ G (p₀, a) =
      (ContinuousLinearMap.fst ℝ P A).prod (fderiv ℝ g (p₀, a)) :=
    (hasFDerivAt_fst.prodMk (hg.differentiable (by simp) (p₀, a)).hasFDerivAt).fderiv
  have hGinj : Injective (fderiv ℝ G (p₀, a)) := by
    rw [hGderiv]
    rintro ⟨p, u⟩ ⟨q, v⟩ heq
    have hpq : p = q := congrArg Prod.fst heq
    subst q
    have heq' := congrArg Prod.snd heq
    change fderiv ℝ g (p₀, a) (p, u) = fderiv ℝ g (p₀, a) (p, v) at heq'
    have heq'' : fderiv ℝ g (p₀, a) (p, 0) + D (p₀, a) u =
        fderiv ℝ g (p₀, a) (p, 0) + D (p₀, a) v := by
      simpa only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ← map_add, Prod.mk_add_mk, add_zero, zero_add] using heq'
    have huv := hD₀ (add_left_cancel heq'')
    rw [huv]
  obtain ⟨V, hV, hVinj⟩ := exists_injOn_nhds_of_injective_fderiv hG hGinj
  refine ⟨V ∩ {z | Injective (D z)}, inter_mem hV hreg, ?_, ?_⟩
  · intro p u v hu hv huv
    exact congrArg Prod.snd (hVinj hu.1 hv.1 (Prod.ext rfl huv))
  · intro z hz
    rw [fderiv_parameter_slice hg]
    exact hz.2

end NormedParameters

section CircleParameters
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A regular circle slice has a common local injectivity neighborhood in
parameter and source, and every slice remains regular throughout that neighborhood. -/
theorem circle_parameterized_local_embedding
    {F : P × Circle → E} {p₀ : P} {x : Circle}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hbase : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) x) :
    ∃ U ∈ 𝓝 (p₀, x),
      (∀ p a b, (p, a) ∈ U → (p, b) ∈ U → F (p, a) = F (p, b) → a = b) ∧
      (∀ z ∈ U, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (z.1, y)) z.2) := by
  let A := EuclideanSpace ℝ (Fin 1)
  let c : OpenPartialHomeomorph Circle A := chartAt A x
  have hx : x ∈ c.source := mem_chart_source A x
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hct : c.target = univ := by
    change (stereographic' (E := ℂ) 1 (-x)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  let g : P × A → E := fun z => F (z.1, c.symm z.2)
  have hg : ContDiff ℝ ∞ g := by
    have hm : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞ g :=
      hF.comp (contMDiff_fst.prodMk (hcs.comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm.contDiff
  have hgbase : Injective (fderiv ℝ (fun u => g (p₀, u)) (c x)) := by
    have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c x) :=
      IsDiffImmersionAt.of_injective_of_finiteDimensional
        ((mdifferentiable_chart (I := 𝓡 1) x).symm.mfderiv_injective (c.map_source hx))
    have hb : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p₀, y)) (c.symm (c x)) := by
      simpa only [c.left_inv hx] using hbase
    have hd := hb.comp hci
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm.injective
    apply hd.mfderiv_injective
    simpa only [g, Function.comp_def, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g (p₀, c x))).symm huv
  obtain ⟨V, hV, hVinj, hVreg⟩ := parameterized_local_injective_of_injective_fderiv hg hgbase
  let U : Set (P × Circle) := {z | (z.1, c z.2) ∈ V ∧ z.2 ∈ c.source}
  have hχ : ContinuousAt (fun z : P × Circle => (z.1, c z.2)) (p₀, x) :=
    continuous_fst.continuousAt.prodMk ((c.continuousAt hx).comp continuous_snd.continuousAt)
  have hU : U ∈ 𝓝 (p₀, x) :=
    inter_mem (hχ.preimage_mem_nhds hV)
      (continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx))
  refine ⟨U, hU, ?_, ?_⟩
  · intro p a b ha hb hab
    apply c.injOn ha.2 hb.2
    apply hVinj p (c a) (c b) ha.1 hb.1
    simpa only [g, c.left_inv ha.2, c.left_inv hb.2] using hab
  · rintro ⟨p, y⟩ hy
    have hgp : ContDiff ℝ ∞ (fun u => g (p, u)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hgi : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun u => g (p, u)) (c y) :=
      (isImmersionAt_of_injective_fderiv hgp (c y) (hVreg (p, c y) hy.1)).isDiffImmersionAt
        (by simp)
    have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c y :=
      IsDiffImmersionAt.of_injective_of_finiteDimensional
        ((mdifferentiable_chart (I := 𝓡 1) x).mfderiv_injective hy.2)
    apply (hgi.comp hci).congr
    filter_upwards [c.open_source.mem_nhds hy.2] with z hz
    simp only [Function.comp_apply, g, c.left_inv hz]

/-- Smooth embeddings of the compact circle are stable in every jointly smooth
finite-dimensional parameter family. The hypotheses contain only joint
smoothness and the genuine smooth embedding of the base slice. -/
theorem eventually_isSmoothEmbedding_circle
    {F : P × Circle → E} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p₀, x))) :
    ∀ᶠ p in 𝓝 p₀, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p, x)) := by
  have hlocal := fun x => circle_parameterized_local_embedding hF
    (hbase.isImmersion.isDiffImmersionAt (by simp) x)
  have hinj : ∀ᶠ p in 𝓝 p₀, Injective (fun x => F (p, x)) :=
    eventually_injective_of_locally_injective hF.continuous hbase.isEmbedding.injective
      (fun x => by obtain ⟨U, hU, hi, _⟩ := hlocal x; exact ⟨U, hU, hi⟩)
  have hreg : ∀ᶠ p in 𝓝 p₀,
      ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x := by
    have hevent := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun p x => IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => F (p, y)) x)
      (fun x (_ : x ∈ (univ : Set Circle)) => by
        obtain ⟨U, hU, _, hr⟩ := hlocal x
        exact Filter.eventually_of_mem hU hr)
    filter_upwards [hevent] with p hp
    exact fun x => hp x (mem_univ _)
  filter_upwards [hinj, hreg] with p hp hr
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨circle_isImmersion_of_isDiffImmersionAt hs hr,
    (hs.continuous.isClosedEmbedding hp).isEmbedding⟩

/-- The parameters at which a jointly smooth family gives genuine circle
embeddings form an open set. -/
theorem isOpen_setOf_isSmoothEmbedding_circle
    {F : P × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) :
    IsOpen {p | Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p, x))} := by
  exact isOpen_iff_mem_nhds.mpr fun _ hp => eventually_isSmoothEmbedding_circle hF hp

/-- A positive parameter radius preserves the genuine smooth embedding. -/
theorem exists_pos_radius_isSmoothEmbedding_circle
    {F : P × Circle → E} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p₀, x))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, dist p p₀ < ε →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (p, x)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_isSmoothEmbedding_circle hF hbase)
  exact ⟨ε, hε, fun p hp => hball hp⟩

end CircleParameters

end KnotHolonomy.Unknotting.DiagramEquivalence





