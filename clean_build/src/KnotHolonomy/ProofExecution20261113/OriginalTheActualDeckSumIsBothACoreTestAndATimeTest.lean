import KnotHolonomy.ProofExecution20261113.OriginalItsSingleDifferentialIsTheSumOnTheSamePhysicalWindow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 65000
set_option maxHeartbeats 160000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8100

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualDeckSumIsBothACoreTestAndATimeTest

universe u

open KnotHolonomy.ProofExecution20261113.OriginalItsSingleDifferentialIsTheSumOnTheSamePhysicalWindow

private theorem vanishes_off_image
    {X : Type u} {σ : X → EuclideanSpace ℝ (Fin 3)} (hinj : Injective σ)
    {π : E → ℝ × X} {K : Set E} {U : F → Q}
    (hs : tsupport U ⊆ ((fun p : ℝ × X => (p.1, σ p.2)) ∘ π) '' K)
    {p : ℝ × X} (hp : p ∉ π '' K) :
    U (p.1, σ p.2) = 0 ∧ fderiv ℝ U (p.1, σ p.2) = 0 := by
  have hout : (p.1, σ p.2) ∉ tsupport U := by
    intro ht
    obtain ⟨x, hx, he⟩ := hs ht
    change ((π x).1, σ (π x).2) = (p.1, σ p.2) at he
    exact hp ⟨x, hx, Prod.ext (Prod.mk.inj he).1 (hinj (Prod.mk.inj he).2)⟩
  exact ⟨image_eq_zero_of_notMem_tsupport hout, fderiv_of_notMem_tsupport ℝ hout⟩

private theorem row_continuous
    {X : Type u} [TopologicalSpace X]
    {a b : ℝ} {σ : X → EuclideanSpace ℝ (Fin 3)}
    {d : X → F} {c e : ℝ × X → Q}
    {U : F → Q} {S : Set (ℝ × X)}
    (hσ : Continuous σ) (hd : Continuous d)
    (hc : ContinuousOn c (Ioo a b ×ˢ Set.univ))
    (he : ContinuousOn e (Ioo a b ×ˢ Set.univ))
    (hU : ContDiff ℝ 1 U) (hS : IsClosed S)
    (hwin : S ⊆ Ioo a b ×ˢ Set.univ)
    (hout : ∀ p ∉ S, U (p.1, σ p.2) = 0 ∧ fderiv ℝ U (p.1, σ p.2) = 0) :
    Continuous (fun p : ℝ × X =>
      fderiv ℝ U (p.1, σ p.2) (d p.2) + c p * U (p.1, σ p.2) -
        U (p.1, σ p.2) * e p) := by
  let ξ := fun p : ℝ × X => (p.1, σ p.2)
  have hξ : Continuous ξ := continuous_fst.prodMk (hσ.comp continuous_snd)
  have hu : Continuous (fun p => U (ξ p)) := hU.continuous.comp hξ
  have hf : Continuous (fun p => fderiv ℝ U (ξ p) (d p.2)) :=
    ((hU.continuous_fderiv one_ne_zero).comp hξ).clm_apply (hd.comp continuous_snd)
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  by_cases hp : p ∈ S
  · have hw : Ioo a b ×ˢ (Set.univ : Set X) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds (hwin hp)
    have hc' := hc.continuousAt hw
    have he' := he.continuousAt hw
    exact (hf.continuousAt.add (hc'.mul hu.continuousAt)).sub (hu.continuousAt.mul he')
  · have hz : (fun _ : ℝ × X => (0 : Q)) =ᶠ[𝓝 p]
        (fun q : ℝ × X =>
          fderiv ℝ U (q.1, σ q.2) (d q.2) + c q * U (q.1, σ q.2) -
            U (q.1, σ q.2) * e q) := by
      filter_upwards [hS.isOpen_compl.mem_nhds hp] with q hq
      obtain ⟨huq, hdq⟩ := hout q hq
      simp [huq, hdq]
    exact continuousAt_const.congr hz

private theorem pair_memLp
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure (ℝ × X)) [IsLocallyFiniteMeasure ν]
    {a b : ℝ} {σ : X → EuclideanSpace ℝ (Fin 3)}
    {D : Fin 4 → X → F} {B A : Fin 4 → ℝ × X → Q}
    {U : F → Q} {S : Set (ℝ × X)}
    (hσ : Continuous σ) (hD : ∀ i, Continuous (D i))
    (hBA : ∀ i, ContinuousOn (B i) (Ioo a b ×ˢ Set.univ) ∧
      ContinuousOn (A i) (Ioo a b ×ˢ Set.univ))
    (hU : ContDiff ℝ 1 U) (hS : IsCompact S)
    (hwin : S ⊆ Ioo a b ×ˢ Set.univ)
    (hout : ∀ p ∉ S, U (p.1, σ p.2) = 0 ∧ fderiv ℝ U (p.1, σ p.2) = 0) :
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let z := fun (p : ℝ × X) (i : Fin 4) =>
      fderiv ℝ U (ξ p) (D i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    MemLp (fun p => U (ξ p)) 2 ν ∧
      MemLp (fun p => (WithLp.toLp 2 (z p) : PiLp 2 (fun _ : Fin 4 => Q))) 2 ν := by
  intro ξ z
  have hξ : Continuous ξ := continuous_fst.prodMk (hσ.comp continuous_snd)
  have hrow : ∀ i, Continuous (fun p => z p i) := by
    intro i
    exact row_continuous hσ (hD i) (hBA i).1 (hBA i).2 hU hS.isClosed hwin hout
  have hz : Continuous z := continuous_pi hrow
  let w : ℝ × X → PiLp 2 (fun _ : Fin 4 => Q) := fun p => WithLp.toLp 2 (z p)
  have hw : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Q)).comp hz
  have hw₀ : ∀ p ∉ S, w p = 0 := by
    intro p hp
    obtain ⟨hu, hf⟩ := hout p hp
    refine PiLp.ext fun i => ?_
    change z p i = 0
    simp [z, ξ, hu, hf]
  constructor
  · exact (hU.continuous.comp hξ).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hS fun p hp => (hout p hp).1)
  · exact hw.memLp_of_hasCompactSupport (HasCompactSupport.intro hS hw₀)

private theorem time_line
    {U : F → Q} (hU : ContDiff ℝ 1 U)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (fun t : ℝ => U (t, z)) ∧
      ∀ t : ℝ, deriv (fun s : ℝ => U (s, z)) t =
        fderiv ℝ U (t, z) (1, 0) := by
  let γ := fun t : ℝ => (t, z)
  have hγ : ContDiff ℝ 1 γ := contDiff_id.prodMk contDiff_const
  refine ⟨hU.comp hγ, ?_⟩
  intro t
  have hdγ : HasDerivAt γ (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hu : HasFDerivAt U (fderiv ℝ U (γ t)) (γ t) :=
    (hU.differentiable one_ne_zero (γ t)).hasFDerivAt
  exact (hu.comp_hasDerivAt t hdγ).deriv

private theorem sections_of_pair
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {a b : ℝ} {σ : X → EuclideanSpace ℝ (Fin 3)}
    {D : Fin 4 → X → F} {B A : Fin 4 → ℝ × X → Q}
    {U : F → Q} {S : Set (ℝ × X)}
    (hD₀ : ∀ y, D 0 y = (1, 0)) (hU : ContDiff ℝ 1 U)
    (hwin : S ⊆ Ioo a b ×ˢ Set.univ)
    (hout : ∀ p ∉ S, U (p.1, σ p.2) = 0 ∧ fderiv ℝ U (p.1, σ p.2) = 0)
    (f : ℝ × X → Q) (w : ℝ × X → PiLp 2 (fun _ : Fin 4 => Q))
    (hrep : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ,
      f p = U (p.1, σ p.2) ∧ ∀ i, w p i =
        fderiv ℝ U (p.1, σ p.2) (D i p.2) + B i p * U (p.1, σ p.2) -
          U (p.1, σ p.2) * A i p) :
    ∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), u t = f (t, y) ∧
        w (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y) := by
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hrep
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  have ha : (a, y) ∉ S := fun h => (lt_irrefl a) (hwin h).1.1
  have hb : (b, y) ∉ S := fun h => (lt_irrefl b) (hwin h).1.2
  obtain ⟨hc, hd⟩ := time_line hU (σ y)
  refine ⟨fun t => U (t, σ y), hc, (hout _ ha).1, (hout _ hb).1, ?_⟩
  filter_upwards [hy] with t ht
  refine ⟨ht.1.symm, ?_⟩
  rw [hd t, ← hD₀ y]
  exact ht.2 0

private theorem represent_pair
    {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}
    (f : ℝ × X → Q) (z : ℝ × X → Fin 4 → Q)
    (hf : MemLp f 2 ν)
    (hz : MemLp (fun p => (WithLp.toLp 2 (z p) : PiLp 2 (fun _ : Fin 4 => Q))) 2 ν) :
    let H := Lp Q 2 ν
    let Y := Lp (PiLp 2 (fun _ : Fin 4 => Q)) 2 ν
    ∃ q : WithLp 2 (H × Y),
      ∀ᵐ p ∂ν, q.fst p = f p ∧ ∀ i, q.snd p i = z p i := by
  intro H Y
  let w : ℝ × X → PiLp 2 (fun _ : Fin 4 => Q) := fun p => WithLp.toLp 2 (z p)
  let g : H := hf.toLp f
  let r : Y := hz.toLp w
  have hg : g =ᵐ[ν] f := hf.coeFn_toLp
  have hr : r =ᵐ[ν] w := hz.coeFn_toLp
  refine ⟨WithLp.toLp 2 (g, r), ?_⟩
  filter_upwards [hg, hr] with p hp hpr
  refine ⟨hp, ?_⟩
  intro i
  change r p i = z p i
  exact congrArg (fun v : PiLp 2 (fun _ : Fin 4 => Q) => v i) hpr

theorem the_actual_deck_sum_is_both_a_core_test_and_a_time_test :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp Q 2 ν
    let F₁ := PiLp 2 (fun _ : Fin 4 => Q)
    let Y := Lp F₁ 2 ν
    let W := WithLp 2 (H × Y)
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D : Fin 4 → X → F)
      (B A : Fin 4 → ℝ × X → Q),
    Continuous σ → Injective σ → (∀ i, Continuous (D i)) →
    (∀ y, D 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B i) (Ioo a b ×ˢ Set.univ) ∧
      ContinuousOn (A i) (Ioo a b ×ˢ Set.univ)) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let Z := fun (U : F → Q) (p : ℝ × X) (i : Fin 4) =>
      fderiv ℝ U (ξ p) (D i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    ∀ (π : E → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (V K : Set E) (v : E → Q),
    let χ := ξ ∘ π
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
    ∃ (U : F → Q) (q : W), ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
      (∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i = Z U p i) ∧
      (∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), u t = q.fst (t, y) ∧
          q.snd (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y)) := by
  intro X _ _ _ _ _ μ _ _ a b ν H F₁ Y W σ D B A hσ hinj hD hD₀ hBA ξ Z
    π Γ _ _ κ V K v χ hV hK hKV hvK hv hκ hact horb hχ L hL hdv hπ hwin
  obtain ⟨U, hU, hs, hvsum, hdsum⟩ :=
    its_single_differential_is_the_sum_on_the_same_physical_window
      Γ κ χ V K v hV hK hKV hvK hv hκ hact horb hχ L hL hdv
  have hS : IsCompact (π '' K) := hK.image_of_continuousOn hπ
  have hsub : π '' K ⊆ Ioo a b ×ˢ Set.univ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hwin hx
  have hout : ∀ p ∉ π '' K, U (p.1, σ p.2) = 0 ∧ fderiv ℝ U (p.1, σ p.2) = 0 :=
    fun _ hp => vanishes_off_image hinj hs hp
  obtain ⟨hf, hz⟩ := pair_memLp ν hσ hD hBA hU hS hsub hout
  obtain ⟨q, hq⟩ := represent_pair (fun p => U (ξ p)) (Z U) hf hz
  refine ⟨U, q, hU, hs, hvsum, hdsum, hq, ?_⟩
  exact sections_of_pair (μ := μ) (σ := σ) (B := B) (A := A)
    hD₀ hU hsub hout q.fst q.snd hq

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp Q 2 ν
    let F₁ := PiLp 2 (fun _ : Fin 4 => Q)
    let Y := Lp F₁ 2 ν
    let W := WithLp 2 (H × Y)
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D : Fin 4 → X → F)
      (B A : Fin 4 → ℝ × X → Q),
    Continuous σ → Injective σ → (∀ i, Continuous (D i)) →
    (∀ y, D 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B i) (Ioo a b ×ˢ Set.univ) ∧
      ContinuousOn (A i) (Ioo a b ×ˢ Set.univ)) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let Z := fun (U : F → Q) (p : ℝ × X) (i : Fin 4) =>
      fderiv ℝ U (ξ p) (D i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    ∀ (π : E → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (V K : Set E) (v : E → Q),
    let χ := ξ ∘ π
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
    ∃ (U : F → Q) (q : W), ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
      (∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i = Z U p i) ∧
      (∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), u t = q.fst (t, y) ∧
          q.snd (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y)) := the_actual_deck_sum_is_both_a_core_test_and_a_time_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualDeckSumIsBothACoreTestAndATimeTest
