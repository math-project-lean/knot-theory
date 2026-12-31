import KnotHolonomy.ProofExecution20261113.OriginalTheSameCutCoefficientRetainsBothRoughDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalTheSmallestCutHasAllThreeJetsForTheSameCoupledSystem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalTheSameCutCoefficientRetainsBothRoughDerivatives
open OriginalTheSmallestCutHasAllThreeJetsForTheSameCoupledSystem

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoFixedInnerCutsRetainOnePhysicalThirdOrderConstant

private abbrev Op := C4 →L[ℂ] C4
private abbrev Coeff := E4 → Op
private abbrev Jet := Fin 4 → Coeff
private abbrev Hess := Fin 4 → Jet
private abbrev Approx := ℕ → Coeff
private abbrev Matrix4 (X : Type) := Fin 4 → Fin 4 → X

private abbrev dx {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (j : Fin 4) (x : E4) :=
  fderiv ℝ f x (S4StereographicMetric.basis j)

-- A single entry, with the same sequence F at both derivative orders.
-- The convergence is local to K, whereas both derivative costs are global.
private def Entry (K : Set E4) (D : ℝ) (H : Coeff) (G : Jet) (T : Hess)
    (F : Approx) : Prop :=
  Continuous H ∧
  (∀ n, ContDiff ℝ ∞ (F n)) ∧
  TendstoUniformlyOn F H atTop K ∧
  (∀ j, MemLp (G j) 4 volume) ∧
  (∀ j k, MemLp (T j k) 4 volume) ∧
  (∀ j, Tendsto (fun n => eLpNorm (fun x => dx (F n) j x - G j x)
    4 (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ j k, Tendsto (fun n => eLpNorm (fun x => dx (dx (F n) j) k x - T j k x)
    4 (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ x ∈ K, ‖H x‖ ≤ D) ∧
  (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) ∧
  (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D)

private theorem entry_mono {K : Set E4} {D L : ℝ} {H : Coeff}
    {G : Jet} {T : Hess} {F : Approx}
    (h : Entry K D H G T F) (hle : D ≤ L) :
    Entry K L H G T F := by
  obtain ⟨hc, hf, hu, mg, mt, tg, tt, bH, bG, bT⟩ := h
  exact ⟨hc, hf, hu, mg, mt, tg, tt,
    fun x hx => (bH x hx).trans hle,
    fun j => (bG j).trans hle,
    fun j k => (bT j k).trans hle⟩

private def cutValue (ρ : E4 → ℝ) (B H : Coeff) : Coeff :=
  fun x => ρ x • H x + B x

private def cutJet (K : Set E4) (ρ : E4 → ℝ) (B H : Coeff) (G : Jet) : Jet :=
  fun j => K.indicator (fun x =>
    (dx ρ j x • H x + ρ x • G j x) + dx B j x)

-- j is differentiated first and k second. In particular the two mixed
-- products use different entries of G even when T is not symmetric.
private def cutHess (K : Set E4) (ρ : E4 → ℝ) (B H : Coeff)
    (G : Jet) (T : Hess) : Hess :=
  fun j k => K.indicator (fun x =>
    dx (dx ρ j) k x • H x +
    dx ρ j x • G k x +
    dx ρ k x • G j x +
    ρ x • T j k x +
    dx (dx B j) k x)

private def cutApprox (ρ : E4 → ℝ) (B : Coeff) (F : Approx) : Approx :=
  fun n => cutValue ρ B (F n)

private def Transforms (K : Set E4) (ρ : E4 → ℝ) (B : Coeff)
    (D L : ℝ) : Prop :=
  ∀ (H : Coeff) (G : Jet) (T : Hess) (F : Approx),
    Entry K D H G T F →
    Entry K L (cutValue ρ B H) (cutJet K ρ B H G)
      (cutHess K ρ B H G T) (cutApprox ρ B F)

private theorem one_correction (K : Set E4) (ρ : E4 → ℝ) (B : Coeff)
    (hK : IsCompact K) (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ ∞ B)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ Transforms K ρ B D L := by
  obtain ⟨L, hL, estimate⟩ :=
    the_same_cut_coefficient_retains_both_rough_derivatives
      K ρ B hK hρ hB D hD
  refine ⟨L, hL, ?_⟩
  intro H G T F h
  obtain ⟨hc, hf, hu, mg, mt, tg, tt, bH, bG, bT⟩ := h
  exact estimate H G T F hc hf hu mg mt tg tt bH bG bT

private def diagonal (B : Coeff) (l s : Fin 4) : Coeff :=
  fun x => if l = s then B x else 0

private def cutMatrix (ρ : E4 → ℝ) (B : Coeff) (H : Matrix4 Coeff) :
    Matrix4 Coeff :=
  fun l s => cutValue ρ (diagonal B l s) (H l s)

-- The constant depends only on the two possible corrections. In the
-- off-diagonal case it is important to cut H as well, even though B is zero.
private theorem diagonal_bound (K : Set E4) (ρ : E4 → ℝ) (B : Coeff)
    (hK : IsCompact K) (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ ∞ B)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ l s, Transforms K ρ (diagonal B l s) D L := by
  obtain ⟨P, hP, onDiag⟩ := one_correction K ρ B hK hρ hB D hD
  obtain ⟨Q, _, offDiag⟩ :=
    one_correction K ρ (fun _ => 0) hK hρ contDiff_const D hD
  refine ⟨max P Q, hP.trans (le_max_left _ _), ?_⟩
  intro l s
  by_cases h : l = s
  · have he : diagonal B l s = B := by
      funext x
      exact ite_eq_left h
    rw [he]
    intro H G T F hentry
    exact entry_mono (onDiag H G T F hentry) (le_max_left _ _)
  · have he : diagonal B l s = fun _ => 0 := by
      funext x
      exact ite_eq_right h
    rw [he]
    intro H G T F hentry
    exact entry_mono (offDiag H G T F hentry) (le_max_right _ _)

-- Collect the entrywise bounds in the order in which the third-order
-- estimate consumes them. All four rows use the same L and the same K.
private def Rows (K : Set E4) (L : ℝ)
    (H : Matrix4 Coeff) (G : Matrix4 Jet) (T : Matrix4 Hess)
    (F : Matrix4 Approx) : Prop :=
  (∀ l s, Continuous (H l s)) ∧
  (∀ l s n, ContDiff ℝ ∞ (F l s n)) ∧
  (∀ l s, TendstoUniformlyOn (F l s) (H l s) atTop K) ∧
  (∀ l s j, MemLp (G l s j) 4 volume) ∧
  (∀ l s j k, MemLp (T l s j k) 4 volume) ∧
  (∀ l s j, Tendsto (fun n => eLpNorm
    (fun x => dx (F l s n) j x - G l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ l s j k, Tendsto (fun n => eLpNorm
    (fun x => dx (dx (F l s n) j) k x - T l s j k x)
    4 (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ l s, ∀ x ∈ K, ‖H l s x‖ ≤ L) ∧
  (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ L) ∧
  (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ L)

private theorem rows_of_entries {K : Set E4} {L : ℝ}
    {H : Matrix4 Coeff} {G : Matrix4 Jet} {T : Matrix4 Hess}
    {F : Matrix4 Approx}
    (h : ∀ l s, Entry K L (H l s) (G l s) (T l s) (F l s)) :
    Rows K L H G T F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l s
    exact (h l s).1
  · intro l s
    exact (h l s).2.1
  · intro l s
    exact (h l s).2.2.1
  · intro l s
    exact (h l s).2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.2.2.2.2.1
  · intro l s
    exact (h l s).2.2.2.2.2.2.2.2.2

private theorem transform_rows {K : Set E4} {ρ : E4 → ℝ} {B : Coeff}
    {D P L : ℝ} (bound : ∀ l s, Transforms K ρ (diagonal B l s) D P)
    (hle : P ≤ L)
    (H : Matrix4 Coeff) (G : Matrix4 Jet) (T : Matrix4 Hess)
    (F : Matrix4 Approx)
    (h : ∀ l s, Entry K D (H l s) (G l s) (T l s) (F l s)) :
    ∃ (G' : Matrix4 Jet) (T' : Matrix4 Hess) (F' : Matrix4 Approx),
      Rows K L (cutMatrix ρ B H) G' T' F' := by
  let G' : Matrix4 Jet :=
    fun l s => cutJet K ρ (diagonal B l s) (H l s) (G l s)
  let T' : Matrix4 Hess :=
    fun l s => cutHess K ρ (diagonal B l s) (H l s) (G l s) (T l s)
  let F' : Matrix4 Approx :=
    fun l s => cutApprox ρ (diagonal B l s) (F l s)
  refine ⟨G', T', F', rows_of_entries ?_⟩
  intro l s
  have entry := bound l s (H l s) (G l s) (T l s) (F l s) (h l s)
  exact entry_mono entry hle

-- Choose the common coefficient bound before the matrix or the fields.
-- Each family of approximants is constructed from F with its own fixed cut.
private theorem paired_rows (K : Set E4) (η θ : E4 → ℝ) (bη bθ : Coeff)
    (hK : IsCompact K) (hη : ContDiff ℝ ∞ η) (hθ : ContDiff ℝ ∞ θ)
    (hbη : ContDiff ℝ ∞ bη) (hbθ : ContDiff ℝ ∞ bθ)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ (H : Matrix4 Coeff) (G : Matrix4 Jet) (T : Matrix4 Hess)
      (F : Matrix4 Approx),
      (∀ l s, Entry K D (H l s) (G l s) (T l s) (F l s)) →
      (∃ (Gη : Matrix4 Jet) (Tη : Matrix4 Hess) (Fη : Matrix4 Approx),
        Rows K L (cutMatrix η bη H) Gη Tη Fη) ∧
      (∃ (Gθ : Matrix4 Jet) (Tθ : Matrix4 Hess) (Fθ : Matrix4 Approx),
        Rows K L (cutMatrix θ bθ H) Gθ Tθ Fθ) := by
  obtain ⟨P, hP, estimateη⟩ := diagonal_bound K η bη hK hη hbη D hD
  obtain ⟨Q, _, estimateθ⟩ := diagonal_bound K θ bθ hK hθ hbθ D hD
  refine ⟨max P Q, hP.trans (le_max_left _ _), ?_⟩
  intro H G T F h
  exact ⟨transform_rows estimateη (le_max_left P Q) H G T F h,
    transform_rows estimateθ (le_max_right P Q) H G T F h⟩

theorem two_fixed_inner_cuts_retain_one_physical_third_order_constant :
∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    K ⊆ Metric.ball x₀ R →
  ∀ (η θ : E4 → ℝ) (bη bθ : E4 → C4 →L[ℂ] C4),
    ContDiff ℝ ∞ η → ContDiff ℝ ∞ θ → ContDiff ℝ ∞ bη → ContDiff ℝ ∞ bθ →
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) → (∀ l s n, ContDiff ℝ ∞ (F l s n)) →
    (∀ l s, TendstoUniformlyOn (F l s) (H l s) atTop K) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F l s n) x
      (S4StereographicMetric.basis j) - G l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H l s x‖ ≤ D) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
  let Lη := fun (l s : Fin 4) (x : E4) =>
    η x • H l s x + (if l = s then bη x else 0)
  let Lθ := fun (l s : Fin 4) (x : E4) =>
    θ x • H l s x + (if l = s then bθ x else 0)
  ∀ (w₀ : Fin 4 → E4 → C4) (J₀ : Fin 4 → Fin 4 → E4 → C4)
    (w₁ : Fin 4 → E4 → C4),
    (∀ s, Function.support (w₀ s) ⊆ K) → (∀ s, MemLp (w₀ s) 2 volume) →
    (∀ s j, Function.support (J₀ s j) ⊆ K) → (∀ s j, MemLp (J₀ s j) 2 volume) →
    (∀ s j, firstWeakJet (w₀ s) (J₀ s j) j) →
    (∀ l, Function.support (w₁ l) ⊆ K) → (∀ l, MemLp (w₁ l) 2 volume) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₁ l) (fun x => ∑ s, Lη l s x (w₀ s x))) →
  ∀ w₂ : Fin 4 → E4 → C4,
    (∀ l, Function.support (w₂ l) ⊆ K) → (∀ l, MemLp (w₂ l) 2 volume) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₂ l) (fun x => ∑ s, Lθ l s x (w₁ s x))) →
  let W := (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
    (eLpNorm (w₁ s) 2 volume).toReal)) + ∑ l, (eLpNorm (w₂ l) 2 volume).toReal
  (∀ l, (eLpNorm (w₂ l) 2 volume).toReal ≤ C * W) ∧
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ MemLp (U l j) 2 volume ∧
      firstWeakJet (w₂ l) (U l j) j ∧ (eLpNorm (U l j) 2 volume).toReal ≤ C * W) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * W) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * W := by
  intro K ε coord σ A a hK hε hσ S hrow hsmall hA x₀ R hR hbox hKB
    η θ bη bθ hη hθ hbη hbθ D hD
  obtain ⟨L, hL, supply⟩ :=
    paired_rows K η θ bη bθ hK hη hθ hbη hbθ D hD
  obtain ⟨C, hC, solve⟩ :=
    the_smallest_cut_has_all_three_jets_for_the_same_coupled_system
      K ε coord σ A a hK hε hσ hrow hsmall hA x₀ R hR hbox hKB L hL
  refine ⟨C, hC, ?_⟩
  intro H G T F hc hf hu mg mt tg tt bH bG bT Lη Lθ
  have raw (l s : Fin 4) : Entry K D (H l s) (G l s) (T l s) (F l s) :=
    ⟨hc l s, hf l s, hu l s, mg l s, mt l s,
      tg l s, tt l s, bH l s, bG l s, bT l s⟩
  obtain ⟨first, second⟩ := supply H G T F raw
  obtain ⟨Gη, Tη, Fη, dataη⟩ := first
  obtain ⟨Gθ, Tθ, Fθ, dataθ⟩ := second
  change Rows K L Lη Gη Tη Fη at dataη
  change Rows K L Lθ Gθ Tθ Fθ at dataθ
  obtain ⟨cη, fη, uη, mgη, _, tgη, _, hηL, gηL, _⟩ := dataη
  obtain ⟨cθ, fθ, uθ, mgθ, mtθ, tgθ, ttθ, hθL, gθL, tθL⟩ := dataθ
  intro w₀ J₀ w₁ s₀ m₀ sJ mJ d₀ s₁ m₁ hw₁ w₂ s₂ m₂ hw₂
  -- The first equation only needs the first-order data. The resulting
  -- middle field is the input of the second equation for these very rows.
  exact solve w₀ J₀ w₁ s₀ m₀ sJ mJ d₀ s₁ m₁
    Lη Gη Fη cη hηL fη uη mgη gηL tgη hw₁
    w₂ s₂ m₂ Lθ Gθ Tθ Fθ
    cθ fθ uθ mgθ mtθ tgθ ttθ hθL gθL tθL hw₂

private theorem checkedExpected :
  ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    K ⊆ Metric.ball x₀ R →
  ∀ (η θ : E4 → ℝ) (bη bθ : E4 → C4 →L[ℂ] C4),
    ContDiff ℝ ∞ η → ContDiff ℝ ∞ θ → ContDiff ℝ ∞ bη → ContDiff ℝ ∞ bθ →
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) → (∀ l s n, ContDiff ℝ ∞ (F l s n)) →
    (∀ l s, TendstoUniformlyOn (F l s) (H l s) atTop K) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F l s n) x
      (S4StereographicMetric.basis j) - G l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H l s x‖ ≤ D) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
  let Lη := fun (l s : Fin 4) (x : E4) =>
    η x • H l s x + (if l = s then bη x else 0)
  let Lθ := fun (l s : Fin 4) (x : E4) =>
    θ x • H l s x + (if l = s then bθ x else 0)
  ∀ (w₀ : Fin 4 → E4 → C4) (J₀ : Fin 4 → Fin 4 → E4 → C4)
    (w₁ : Fin 4 → E4 → C4),
    (∀ s, Function.support (w₀ s) ⊆ K) → (∀ s, MemLp (w₀ s) 2 volume) →
    (∀ s j, Function.support (J₀ s j) ⊆ K) → (∀ s j, MemLp (J₀ s j) 2 volume) →
    (∀ s j, firstWeakJet (w₀ s) (J₀ s j) j) →
    (∀ l, Function.support (w₁ l) ⊆ K) → (∀ l, MemLp (w₁ l) 2 volume) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₁ l) (fun x => ∑ s, Lη l s x (w₀ s x))) →
  ∀ w₂ : Fin 4 → E4 → C4,
    (∀ l, Function.support (w₂ l) ⊆ K) → (∀ l, MemLp (w₂ l) 2 volume) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₂ l) (fun x => ∑ s, Lθ l s x (w₁ s x))) →
  let W := (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
    (eLpNorm (w₁ s) 2 volume).toReal)) + ∑ l, (eLpNorm (w₂ l) 2 volume).toReal
  (∀ l, (eLpNorm (w₂ l) 2 volume).toReal ≤ C * W) ∧
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ MemLp (U l j) 2 volume ∧
      firstWeakJet (w₂ l) (U l j) j ∧ (eLpNorm (U l j) 2 volume).toReal ≤ C * W) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * W) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * W := two_fixed_inner_cuts_retain_one_physical_third_order_constant

end KnotHolonomy.ProofExecution20261113.OriginalTwoFixedInnerCutsRetainOnePhysicalThirdOrderConstant
