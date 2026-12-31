import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
import KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped Topology ContDiff

open KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
open private extend_slice from KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindowSaturation

universe u v w

theorem saturated_smooth_column_for_the_same_return :
    ∀ {P X T : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q] [T2Space Q]
      (A : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] T) (e : P ≃L[ℝ] T),
    (∀ z, A 0 z = z) → ContDiff ℝ ∞ (fun q : P × X => A q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => A (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ c : X → P, c x = 0 → ContinuousAt c x →
    (∀ᶠ z in 𝓝 x, A (c z) z - x ∈ R.ker) →
    ∀ proj : X → Q, Continuous proj → IsOpenMap proj →
    ∀ (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ y z, proj y = proj z → ∃ F H : X → X,
      Ad H ∧ F y = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    ∀ B : X →L[ℝ] X →L[ℝ] Y,
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, V F (B p z) = B (L p) (L z)) →
    ∀ (D : Set X) (J : P → X → X),
    (∀ b, ContDiff ℝ ∞ (fun p => J p b)) →
    (∀ᶠ z in 𝓝 x, A (c z) z ∈ D ∧ Ad (J (c z)) ∧ J (c z) (A (c z) z) = z) →
    Ad id → (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    V id = LinearMap.id →
    (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) →
    ∀ K : Set Q, IsCompact K →
    ∃ (O : Set X) (W : Set Q) (a : ℝ),
      IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      (∀ z ∈ O, A (c z) z - x ∈ R.ker ∧ A (c z) z ∈ D) ∧
      IsOpen W ∧ proj x ∈ W ∧ 0 < a ∧ Metric.closedBall x a ⊆ O ∩ proj ⁻¹' W ∧
      K ⊆ (closure W)ᶜ ∪ proj '' O ∧ IsOpen (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) ∧
      ∀ (p q : X) (χ : X → ℝ), ContDiff ℝ ∞ χ →
      (∀ z ∈ D, z ∉ Metric.closedBall x a → χ z • B p q = 0) →
      (∀ F, Ad F → ∀ z ∈ D, F z ∈ D → V F (χ z • B p q) = χ (F z) • B p q) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (χ z • B p q)) ∧
        (∀ y, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = y) → G y = 0) ∧
        (∀ F, Ad F → ∀ y, G (F y) = V F (G y)) ∧ (∀ z ∈ D, G z = χ z • B p q) ∧
        (∀ y, proj y ∉ W → G y = 0) ∧ ContDiffOn ℝ ∞ G (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) := by
  intro P X T Y Q _ _ _ _ _ _ _ _ _ _ _ _ _
    A x U R e hzero hg horbit he c hc hcont hslice proj hπ hopen
    Ad V hfix hcomp haff hmove B hB D J hJ hret hid hinv hI hV K hK
  obtain ⟨O,W,a,hO,hx,hcO,hD,hW,hxW,ha,hball,hKW,hopenΩ,hcol⟩ :=
    smooth_window_for_the_same_return A x U R e hzero hg horbit he c hc hcont hslice
      proj hπ hopen Ad V hfix hcomp haff hmove B hB D J hJ hret K hK
  refine ⟨O,W,a,hO,hx,hcO,hD,hW,hxW,ha,hball,hKW,hopenΩ,?_⟩
  intro p q χ hχ hs hloc
  obtain ⟨G,hdesc,hoff,heq,hsliceG⟩ :=
    extend_slice Ad hid hcomp hinv V hI hV D (fun z => χ z • B p q) hloc
  exact ⟨G,hdesc,hoff,heq,hsliceG,hcol p q χ hχ hs G hdesc hoff⟩

private theorem checkedExpected :
  ∀ {P X T : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q] [T2Space Q]
      (A : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] T) (e : P ≃L[ℝ] T),
    (∀ z, A 0 z = z) → ContDiff ℝ ∞ (fun q : P × X => A q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => A (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ c : X → P, c x = 0 → ContinuousAt c x →
    (∀ᶠ z in 𝓝 x, A (c z) z - x ∈ R.ker) →
    ∀ proj : X → Q, Continuous proj → IsOpenMap proj →
    ∀ (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ y z, proj y = proj z → ∃ F H : X → X,
      Ad H ∧ F y = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    ∀ B : X →L[ℝ] X →L[ℝ] Y,
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, V F (B p z) = B (L p) (L z)) →
    ∀ (D : Set X) (J : P → X → X),
    (∀ b, ContDiff ℝ ∞ (fun p => J p b)) →
    (∀ᶠ z in 𝓝 x, A (c z) z ∈ D ∧ Ad (J (c z)) ∧ J (c z) (A (c z) z) = z) →
    Ad id → (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    V id = LinearMap.id →
    (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) →
    ∀ K : Set Q, IsCompact K →
    ∃ (O : Set X) (W : Set Q) (a : ℝ),
      IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      (∀ z ∈ O, A (c z) z - x ∈ R.ker ∧ A (c z) z ∈ D) ∧
      IsOpen W ∧ proj x ∈ W ∧ 0 < a ∧ Metric.closedBall x a ⊆ O ∩ proj ⁻¹' W ∧
      K ⊆ (closure W)ᶜ ∪ proj '' O ∧ IsOpen (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) ∧
      ∀ (p q : X) (χ : X → ℝ), ContDiff ℝ ∞ χ →
      (∀ z ∈ D, z ∉ Metric.closedBall x a → χ z • B p q = 0) →
      (∀ F, Ad F → ∀ z ∈ D, F z ∈ D → V F (χ z • B p q) = χ (F z) • B p q) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (χ z • B p q)) ∧
        (∀ y, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = y) → G y = 0) ∧
        (∀ F, Ad F → ∀ y, G (F y) = V F (G y)) ∧ (∀ z ∈ D, G z = χ z • B p q) ∧
        (∀ y, proj y ∉ W → G y = 0) ∧ ContDiffOn ℝ ∞ G (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) := saturated_smooth_column_for_the_same_return.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindowSaturation
